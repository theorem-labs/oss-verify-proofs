(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
Open Scope Z_scope.

#[local] Notation gzst := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst (only parsing).
#[local] Notation pos := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_pos (only parsing).
#[local] Notation skip := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_skip (only parsing).
#[local] Notation have := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_have (only parsing).

 
Definition GZ_OFF_MAX : Z := 2^63 - 1.      
Definition GZ_BND : Z := 2^62.              
Definition GZ_STEP : Z := 2^21.             
Definition GZ_STEPS_MAX : Z := 65536.       

 
 
Definition gz_sum (g : gzst) : Z := pos g + skip g + have g.
 
Definition gz_lowU (g : gzst) : Prop := 0 <= skip g /\ 0 <= pos g + have g.
 
Definition gz_bndU (g : gzst) : Prop := gz_lowU g /\ gz_sum g <= GZ_BND.
 
Definition gz_runU (s : Z) (g : gzst) : Prop := gz_lowU g /\ gz_sum g <= GZ_STEP * (s + 1).

 
 
Definition gz_runU_bnd_stmt : Prop :=
  forall s g, 0 <= s <= GZ_STEPS_MAX -> gz_runU s g -> gz_bndU g.
 
Definition gz_runU_step_stmt : Prop :=
  forall s g g', 0 <= s -> gz_runU s g -> gz_lowU g' -> gz_sum g' <= gz_sum g + GZ_STEP -> gz_runU (s + 1) g'.
 
Definition gz_runU_mono_stmt : Prop :=
  forall s s' g, s <= s' -> gz_runU s g -> gz_runU s' g.
 
Definition gz_room_stmt : Prop :=
  forall g e, gz_bndU g -> 0 <= have g < 2^32 -> 0 <= e <= 2^32 ->
       pos g + skip g + e <= GZ_OFF_MAX                                   

    /\ pos g + have g + 1 <= GZ_OFF_MAX                                    

    /\ - 2^63 < pos g - 1                                                  
    /\ - 2^63 < pos g + skip g                                             
    /\ (forall p, 0 <= p -> - 2^63 <= p - (pos g + have g)).              
 
Definition gz_pos_low_stmt : Prop :=
  forall g, gz_lowU g -> have g <= 2 * GzStateS.gz_size g -> - (2 * GzStateS.gz_size g) <= pos g.

 
 
Definition gz_lowU_shift_stmt : Prop :=
  forall g g', gz_lowU g -> skip g' = skip g -> pos g' + have g' = pos g + have g -> gz_lowU g'.
 
Definition gz_lowU_skipcvt_stmt : Prop :=
  forall g g' n, gz_lowU g -> 0 <= n <= skip g -> pos g' = pos g + n -> skip g' = skip g - n -> 0 <= have g' ->
    have g' = have g \/ have g' = have g - n -> gz_lowU g'.
 
Definition gz_lowU_refill_stmt : Prop :=
  forall g g', gz_lowU g -> have g = 0 -> pos g' = pos g -> skip g' = skip g -> 0 <= have g' -> gz_lowU g'.
 
Definition gz_lowU_set_stmt : Prop :=
  forall g' p, 0 <= p -> pos g' = p -> have g' = 0 -> skip g' = 0 -> gz_lowU g'.
 
Definition gz_lowU_seek_stmt : Prop :=
  forall g g' n off, gz_lowU g -> 0 <= n <= have g -> pos g' = pos g + n -> have g' = have g - n -> 0 <= off ->
    skip g' = off -> gz_lowU g'.
