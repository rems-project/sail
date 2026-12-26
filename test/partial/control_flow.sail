default Order dec

$include <prelude.sail>

// Tests for partially evaluating control flow that depends on an
// unknown value. The expected result of each function must include every
// value it can return.

union exception = { Oops : unit, Num : int }
union U = { A : int, B : unit }
register R : int

val unk : unit -> bool
function unk() = {
    let b : bool = undefined;
    b
}

// state at an early return is kept: R is 1 or 2
val ret_state_callee : bool -> unit
function ret_state_callee(b) = {
    R = 0;
    if b then {
        R = 1;
        return ()
    };
    R = 2
}
val ret_state : unit -> int
function ret_state() = {
    ret_state_callee(unk());
    R
}

// exceptions propagate through calls and carry a value: 5 or 6
val thrower : bool -> int
function thrower(b) = {
    if b then {
        throw Num(5)
    };
    6
}
val exn_value : unit -> int
function exn_value() = try {
    thrower(unk())
} catch {
    Num(n) => n,
    _ => 0,
}

// inner handler does not match, rethrown to the outer one: 1 or 7
val rethrow : unit -> int
function rethrow() = try {
    try {
        if unk() then {
            throw Oops()
        };
        7
    } catch {
        Num(n) => n,
    }
} catch {
    Oops() => 1,
    _ => 2,
}

// handler sees bindings from outside the try: 1
val shadow : unit -> int
function shadow() = {
    let x = 1;
    try {
        let x = 2;
        throw Oops()
    } catch {
        _ => x,
    }
}

// variable assigned before the throw: 3 or 4
val vars : unit -> int
function vars() = {
    var x : int = 0;
    try {
        x = 3;
        if unk() then {
            throw Oops()
        };
        x = 4
    } catch {
        _ => (),
    };
    x
}

// diverged branch does not pollute the state: exactly 2
val dead_branch : unit -> int
function dead_branch() = {
    R = 2;
    if unk() then {
        R = 100;
        exit(())
    };
    R
}

// return inside try inside function: 1 or 9
val ret_in_try : unit -> int
function ret_in_try() = {
    try {
        if unk() then {
            return 1
        };
        throw Oops()
    } catch {
        _ => 9,
    }
}

// after a tuple element diverges, later elements are not evaluated: 0
val efct : unit -> int
function efct() = {
    R = 55;
    0
}
val arg_div : unit -> int
function arg_div() = {
    R = 0;
    try {
        let z : (int, int) = (
                if true then {
                    throw Oops()
                } else {
                    1
                },
                efct(),
            );
        ()
    } catch {
        _ => (),
    };
    R
}

// guard: 1 or 2
val g : bool -> int
function g(b) = match 3 {
    x if b => 1,
    _ => 2,
}
val guards : unit -> int
function guards() = g(unk())

// boolean match on unknown: 1 or 2
val mbool : unit -> int
function mbool() = match unk() {
    true => 1,
    false => 2,
}

// matching on an unknown union
val munion : unit -> int
function munion() = match if unk() then {
    A(1)
} else {
    B()
} {
    A(_) => 1,
    B() => 2,
}

// return from inside a loop: any of 0 to 3, or 10
val loop : unit -> int
function loop() = {
    foreach (i from 0 to 3) {
        if unk() then {
            return i
        }
    };
    10
}

val both : unit -> int
function both() = {
    if unk() then {
        return 1
    } else {
        return 2
    }
}
val tup : unit -> int
function tup() = {
    var x : int = 0;
    if unk() then {
        (x, R) = (1, 2)
    } else {
        x = 5
    };
    x
}
val vecidx : unit -> bits(8)
function vecidx() = {
    let i : range(0, 7) = undefined;
    var v : bits(8) = 0x00;
    v[i] = bitone;
    v
}

val mpair : unit -> int
function mpair() = {
    let p : (bool, bool) = undefined;
    match p {
        (true, _) => 1,
        (_, true) => 2,
        _ => 3,
    }
}

// Exit: only the executions that don't exit return 7
val cond_exit : unit -> int
function cond_exit() = {
    if unk() then {
        exit(())
    };
    7
}

val early_return : unit -> int
function early_return() = {
    if unk() then {
        return 1
    };
    2
}

// A write that does not happen after a throw: 0 or 1
val throw_write : unit -> int
function throw_write() = {
    R = 0;
    try {
        if unk() then {
            throw Oops()
        };
        R = 1
    } catch {
        _ => (),
    };
    R
}

// A register write at an unknown index
register V : bits(8)
val regidx : unit -> bits(8)
function regidx() = {
    let i : range(0, 7) = undefined;
    V = 0x00;
    V[i] = bitone;
    V
}
