(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate InflateInvC to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/zspec/zmodel/InflateInvKit.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState InflateInv InflateInvCall InflateInvW.
Import ListNotations.
Local Open Scope Z_scope.

 
Definition bcnt (w : iw) : Prop := ir_bits (w_r w) <= 39 /\ ir_bits (w_r w) <= 8 * ir_next (w_r w) + 7.

Section PINVC.
  Variables (NI NO WN TOT0 : Z).
   
  Definition pinvc (w : iw) : Prop :=
    (0 <= NI < 2 ^ 32 /\ 0 <= NO < 2 ^ 32) /\ LRNGq NI NO WN TOT0 w /\ sinv (w_s w) /\ xinv w /\ bcnt w /\ cinv w /\ WCL (w_s w).
   
  Definition apostc (w : iw) (a : ares unit) : Prop :=
    match a with
    | ARun _ w' => pinvc w' /\ PHI w' < PHI w
    | ALeave w' => LRNGq NI NO WN TOT0 w' /\ sinv (w_s w') /\ bcnt w' /\ cks (w_s w') /\ WCLX w'
    | ARet _ w' => LRNGq NI NO WN TOT0 w' /\ sinv (w_s w') /\ bcnt w'
                   /\ (is_hold (w_s w') = ir_hold (w_r w') /\ is_bits (w_s w') = ir_bits (w_r w')) /\ cks (w_s w') /\ WCLX w'
    end.
End PINVC.

 
Definition UIc (s : inflate_state) : Prop := UR s /\ sinv s /\ is_bits s <= 39 /\ cks s.



Definition arr_pad4 (a : arr) : arr := arr_init (arr_len a + 4) (fun i => arr_get a (i - 4)).
Definition wpad (w : iw) : iw :=
  mkW (w_s w) (icset_next_in (icset_input (w_c w) (arr_pad4 (ic_input (w_c w)))) (ic_next_in (w_c w) + 4))
      (irset_in (irset_next (w_r w) (ir_next (w_r w) + 4)) (ir_in (w_r w) + 4)).
