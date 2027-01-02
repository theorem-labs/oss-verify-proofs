(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * UB.RtBud -- the long-stream budget as a parameter (pc-inflate,           ;           (ii)). NEW.
    [RtBud] carries the budget [rt_bud] (any integer at least 2^64) and that bound. Every file that bounds a
    whole-stream input count is a Section with [Context `{RtBud}]; the top quantifies over the instance and the
    consumer instantiates it from its stream (rt_bud := max (2^64) (|enc| + 6)).
    The budget is a Z field, not a notation over Z.of_nat: cbn hangs on [Z.of_nat k] for a variable k next to a
    large literal (measured,       ZzBudCbn3), and a one-field class would be definitional. lia gets the bound
    from [rt_bud_ge] where it needs it. *)

From Stdlib Require Import ZArith.

Class RtBud : Type := { rt_bud : Z ; rt_bud_ge : (2 ^ 64 <= rt_bud)%Z }.
