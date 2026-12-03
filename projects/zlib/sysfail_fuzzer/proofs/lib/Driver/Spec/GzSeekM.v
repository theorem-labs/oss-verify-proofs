(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate GzSeekM to the zlib scripted driver library from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/ZIface.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState ZHooksS GzErrorS GzReadM GzWriteRun.
Local Open Scope Z_scope.

Definition Z_BUF_ERROR : Z := -5.



Definition gzrewind_ok (g : gzst) : bool :=
  (gz_mode g =? GZ_READ) && ((gz_err g =? Z_OK) || (gz_err g =? Z_BUF_ERROR)).

Definition gzrewind_m {G} (hk : ZHooksS.gzhooks G) (g : gzst) : ZIface.SM G (Z * gzst) :=
  if gzrewind_ok g then
    ZIface.sbind (ZHooksS.gh_lseek hk (gz_fd g) (gz_start g) SysState.SEEK_SET) (fun r =>
      if r =? -1 then ZIface.sret (-1, g)
      else ZIface.sbind (GzErrorS.gz_msg_free_h hk g) (fun _ => ZIface.sret (0, gz_reset_m g)))
  else ZIface.sret (-1, g).



Definition GZ_OFF_MAX : Z := 2 ^ 63 - 1.

Inductive seekp : Type :=
  | SkRefuse                        
  | SkCopy (disp pos : Z)           
  | SkBack (pos : Z)                
  | SkTail (pos : Z).               

Definition gzseek64_plan (g : gzst) (offset whence : Z) : seekp :=
  if negb ((gz_mode g =? GZ_READ) || (gz_mode g =? GZ_WRITE)) then SkRefuse                   
  else if negb ((gz_err g =? Z_OK) || (gz_err g =? Z_BUF_ERROR)) then SkRefuse               
  else if negb ((whence =? SysState.SEEK_SET) || (whence =? SysState.SEEK_CUR)) then SkRefuse   
  else
    let pos0 := if whence =? SysState.SEEK_SET then 0
                else SysState.s64 (gz_pos g + (if gz_past g =? 0 then gz_skip g else 0)) in
    if (0 <? pos0) && (GZ_OFF_MAX - pos0 <? offset) then SkRefuse                               
    else if offset <? SysState.s64 (- pos0) then SkRefuse                                       
    else
      let pos := SysState.s64 (pos0 + offset) in
      if (gz_pos g <? 0) && (GZ_OFF_MAX + gz_pos g <? pos) then SkRefuse                        
      else if (gz_mode g =? GZ_READ) && (gz_how g =? COPY)                                      
      then SkCopy (SysState.s64 (pos - SysState.s64 (gz_pos g + gz_have g))) pos
      else if pos <? gz_pos g then (if gz_mode g =? GZ_READ then SkBack pos else SkRefuse)      
      else SkTail pos.



Definition gz_seek_copy (g : gzst) (pos : Z) : gzst :=
  gz_set_pos pos (gz_set_avail_in 0 (gz_set_errmsg Z_OK GzNoMsg
    (gz_set_skip 0 (gz_set_past 0 (gz_set_eof 0 (gz_set_have 0 g)))))).

 
Definition gz_seek_skip (g : gzst) (have next pos skip : Z) : gzst :=
  gz_set_skip skip (gz_set_pos pos (gz_set_next next (gz_set_have have g))).



Definition gz_seek_tail (g : gzst) (pos : Z) : Z * gzst :=
  let off := SysState.s64 (pos - gz_pos g) in
  if gz_mode g =? GZ_READ then
    let n := if gz_have g >? off then off else gz_have g in
    (pos, gz_seek_skip g (gz_have g - n) (gz_next g + n) (SysState.s64 (gz_pos g + n)) (SysState.s64 (off - n)))
  else (pos, gz_seek_skip g (gz_have g) (gz_next g) (gz_pos g) off).

Definition gzseek64_m {G} (hk : ZHooksS.gzhooks G) (g : gzst) (offset whence : Z) : ZIface.SM G (Z * gzst) :=
  match gzseek64_plan g offset whence with
  | SkRefuse => ZIface.sret (-1, g)
  | SkCopy disp pos =>
      ZIface.sbind (ZHooksS.gh_lseek hk (gz_fd g) disp SysState.SEEK_CUR) (fun r =>                   
        if r =? -1 then ZIface.sret (-1, g)
        else ZIface.sbind (GzErrorS.gz_msg_free_h hk g) (fun _ => ZIface.sret (pos, gz_seek_copy g pos)))
  | SkBack pos =>
      ZIface.sbind (gzrewind_m hk g) (fun p => let '(rr, g1) := p in                                  
        if rr =? -1 then ZIface.sret (-1, g1) else ZIface.sret (gz_seek_tail g1 pos))
  | SkTail pos => ZIface.sret (gz_seek_tail g pos)
  end.

Definition gzseek_m {G} := @gzseek64_m G.



Definition gzseek64_plan_z (g : gzst) (offset whence : Z) : seekp :=
  if negb ((gz_mode g =? GZ_READ) || (gz_mode g =? GZ_WRITE)) then SkRefuse
  else if negb ((gz_err g =? Z_OK) || (gz_err g =? Z_BUF_ERROR)) then SkRefuse
  else if negb ((whence =? SysState.SEEK_SET) || (whence =? SysState.SEEK_CUR)) then SkRefuse
  else
    let pos0 := if whence =? SysState.SEEK_SET then 0
                else gz_pos g + (if gz_past g =? 0 then gz_skip g else 0) in
    if (0 <? pos0) && (GZ_OFF_MAX - pos0 <? offset) then SkRefuse
    else if offset <? - pos0 then SkRefuse
    else
      let pos := pos0 + offset in
      if (gz_pos g <? 0) && (GZ_OFF_MAX + gz_pos g <? pos) then SkRefuse
      else if (gz_mode g =? GZ_READ) && (gz_how g =? COPY) then SkCopy (pos - (gz_pos g + gz_have g)) pos
      else if pos <? gz_pos g then (if gz_mode g =? GZ_READ then SkBack pos else SkRefuse)
      else SkTail pos.

Definition gz_seek_tail_z (g : gzst) (pos : Z) : Z * gzst :=
  let off := pos - gz_pos g in
  if gz_mode g =? GZ_READ then
    let n := if gz_have g >? off then off else gz_have g in
    (pos, gz_seek_skip g (gz_have g - n) (gz_next g + n) (gz_pos g + n) (off - n))
  else (pos, gz_seek_skip g (gz_have g) (gz_next g) (gz_pos g) off).

Lemma s64_id : forall x, -2 ^ 63 <= x < 2 ^ 63 -> SysState.s64 x = x.
Proof.
  intros x H. unfold SysState.s64, SysState.m64.
  destruct (Z_le_gt_dec 0 x) as [Hp|Hn].
  - rewrite Z.mod_small by lia. destruct (Z.ltb_spec x (2 ^ 63)); lia.
  - rewrite <- (Z_mod_plus_full x 1 (2 ^ 64)). rewrite Z.mod_small by lia.
    destruct (Z.ltb_spec (x + 1 * 2 ^ 64) (2 ^ 63)); lia.
Qed.

Lemma gz_seek_tail_nowrap : forall g pos,
  -2 ^ 32 <= gz_pos g <= 2 ^ 62 -> 0 <= gz_have g < 2 ^ 32 -> gz_pos g <= pos -> pos <= GZ_OFF_MAX ->
  pos - gz_pos g <= GZ_OFF_MAX ->
  gz_seek_tail g pos = gz_seek_tail_z g pos.
Proof.
  intros g pos Hp Hh Hle Hpos Hmax. unfold GZ_OFF_MAX in Hpos, Hmax. unfold gz_seek_tail, gz_seek_tail_z.
  rewrite (s64_id (pos - gz_pos g)) by lia.
  destruct (gz_mode g =? GZ_READ); [|reflexivity].
  destruct (Z.gtb_spec (gz_have g) (pos - gz_pos g)).
  - rewrite (s64_id (gz_pos g + (pos - gz_pos g))) by lia.
    rewrite (s64_id (pos - gz_pos g - (pos - gz_pos g))) by lia. reflexivity.
  - rewrite (s64_id (gz_pos g + gz_have g)) by lia.
    rewrite (s64_id (pos - gz_pos g - gz_have g)) by lia. reflexivity.
Qed.

Lemma gz_reset_m_pos_have : forall g, gz_pos (gz_reset_m g) = 0 /\ gz_have (gz_reset_m g) = 0.
Proof. intros g. split; reflexivity. Qed.

Lemma gzseek64_plan_nowrap : forall g offset whence,
  -2 ^ 32 <= gz_pos g <= 2 ^ 62 -> 0 <= gz_skip g < 2 ^ 62 -> 0 <= gz_have g < 2 ^ 32 -> -2 ^ 63 <= offset < 2 ^ 63 ->
  gzseek64_plan g offset whence = gzseek64_plan_z g offset whence.
Proof.
  intros g offset whence Hp Hk Hh Ho. unfold gzseek64_plan, gzseek64_plan_z. cbv zeta.
  destruct (negb ((gz_mode g =? GZ_READ) || (gz_mode g =? GZ_WRITE))); [reflexivity|].
  destruct (negb ((gz_err g =? Z_OK) || (gz_err g =? Z_BUF_ERROR))); [reflexivity|].
  destruct (negb ((whence =? SysState.SEEK_SET) || (whence =? SysState.SEEK_CUR))); [reflexivity|].
  assert (HX : 0 <= (if gz_past g =? 0 then gz_skip g else 0) < 2 ^ 62) by (destruct (gz_past g =? 0); lia).
  rewrite (s64_id (gz_pos g + (if gz_past g =? 0 then gz_skip g else 0))) by lia.
  set (P0 := if whence =? SysState.SEEK_SET then 0 else gz_pos g + (if gz_past g =? 0 then gz_skip g else 0)).
  assert (HP0 : -2 ^ 32 <= P0 < 2 ^ 63) by (unfold P0; destruct (whence =? SysState.SEEK_SET); lia).
  rewrite (s64_id (- P0)) by lia.
  destruct ((0 <? P0) && (GZ_OFF_MAX - P0 <? offset)) eqn:G1; [reflexivity|].
  destruct (offset <? - P0) eqn:G2; [reflexivity|].
  assert (HPO : 0 <= P0 + offset <= GZ_OFF_MAX).
  { apply Z.ltb_ge in G2. apply Bool.andb_false_iff in G1. unfold GZ_OFF_MAX in *.
    destruct G1 as [G1|G1]; apply Z.ltb_ge in G1; lia. }
  rewrite (s64_id (P0 + offset)) by (unfold GZ_OFF_MAX in HPO; lia).
  set (POS := P0 + offset) in *.
  destruct ((gz_pos g <? 0) && (GZ_OFF_MAX + gz_pos g <? POS)) eqn:G3; [reflexivity|].
  assert (HD : POS - gz_pos g <= GZ_OFF_MAX).
  { apply Bool.andb_false_iff in G3. unfold GZ_OFF_MAX in *.
    destruct G3 as [G3|G3]; apply Z.ltb_ge in G3; lia. }
  destruct ((gz_mode g =? GZ_READ) && (gz_how g =? COPY)); [|reflexivity].
  unfold GZ_OFF_MAX in HD, HPO.
  rewrite (s64_id (gz_pos g + gz_have g)) by lia.
  rewrite (s64_id (POS - (gz_pos g + gz_have g))) by lia. reflexivity.
Qed.

 
Lemma gzseek64_plan_z_pos : forall g offset whence pos,
  -2 ^ 32 <= gz_pos g <= 2 ^ 62 -> 0 <= gz_skip g < 2 ^ 62 -> -2 ^ 63 <= offset < 2 ^ 63 ->
  gzseek64_plan_z g offset whence = SkTail pos \/ gzseek64_plan_z g offset whence = SkBack pos ->
  0 <= pos <= GZ_OFF_MAX /\ pos - gz_pos g <= GZ_OFF_MAX.
Proof.
  intros g offset whence pos Hp Hk Ho HT. unfold gzseek64_plan_z in HT. cbv zeta in HT.
  destruct (negb ((gz_mode g =? GZ_READ) || (gz_mode g =? GZ_WRITE))); [destruct HT; discriminate|].
  destruct (negb ((gz_err g =? Z_OK) || (gz_err g =? Z_BUF_ERROR))); [destruct HT; discriminate|].
  destruct (negb ((whence =? SysState.SEEK_SET) || (whence =? SysState.SEEK_CUR))); [destruct HT; discriminate|].
  assert (HX : 0 <= (if gz_past g =? 0 then gz_skip g else 0) < 2 ^ 62) by (destruct (gz_past g =? 0); lia).
  set (P0 := if whence =? SysState.SEEK_SET then 0 else gz_pos g + (if gz_past g =? 0 then gz_skip g else 0)) in HT.
  assert (HP0 : -2 ^ 32 <= P0 < 2 ^ 63) by (unfold P0; destruct (whence =? SysState.SEEK_SET); lia).
  destruct ((0 <? P0) && (GZ_OFF_MAX - P0 <? offset)) eqn:G1; [destruct HT; discriminate|].
  destruct (offset <? - P0) eqn:G2; [destruct HT; discriminate|].
  destruct ((gz_pos g <? 0) && (GZ_OFF_MAX + gz_pos g <? P0 + offset)) eqn:G3; [destruct HT; discriminate|].
  apply Z.ltb_ge in G2. apply Bool.andb_false_iff in G1. apply Bool.andb_false_iff in G3. unfold GZ_OFF_MAX in *.
  destruct ((gz_mode g =? GZ_READ) && (gz_how g =? COPY)); [destruct HT; discriminate|].
  assert (E : pos = P0 + offset).
  { destruct (P0 + offset <? gz_pos g); [destruct (gz_mode g =? GZ_READ)|];
      destruct HT as [HT|HT]; inversion HT; reflexivity. }
  subst pos.
  destruct G1 as [G1|G1]; apply Z.ltb_ge in G1; destruct G3 as [G3|G3]; apply Z.ltb_ge in G3; lia.
Qed.

 


Definition gz_rhinv_reset_m_stmt : Prop :=
  forall g, GzReadM.gz_rhinv g -> GzReadM.gz_rhinv (gz_reset_m g).
 
Definition gz_rhinv_seek_copy_stmt : Prop :=
  forall g pos, GzReadM.gz_rhinv g -> GzReadM.gz_rhinv (gz_seek_copy g pos).


Definition gz_rhinv_seek_tail_stmt : Prop :=
  forall g pos, GzReadM.gz_rhinv g -> gz_pos g <= pos -> pos - gz_pos g <= GZ_OFF_MAX ->
    GzReadM.gz_rhinv (snd (gz_seek_tail g pos)).
 
Definition gz_wokw_seek_tail_stmt : Prop :=
  forall g pos, gz_mode g = GZ_WRITE -> GzWriteRun.gz_wokw g -> gz_pos g <= pos -> pos - gz_pos g <= GZ_OFF_MAX ->
    GzWriteRun.gz_wokw (snd (gz_seek_tail g pos)).



Local Ltac gzred :=
  cbn [fst snd gz_reset_m gz_seek_copy gz_seek_skip gz_set_pos gz_set_avail_in gz_set_errmsg gz_set_skip gz_set_past gz_set_eof
       gz_set_have gz_set_next gz_set_msg gz_set_err
       gz_self gz_have gz_next gz_pos gz_mode gz_fd gz_path_blk gz_path gz_size gz_want gz_in gz_out gz_direct gz_junk
       gz_how gz_again gz_start gz_eof gz_past gz_level gz_strategy gz_reset gz_finish gz_skip gz_err gz_msg gz_next_in
       gz_avail_in gz_next_out gz_avail_out gz_strm].
Lemma gz_rhinv_reset_m : gz_rhinv_reset_m_stmt.
Proof.
  intros g H. pose proof H as H0. unfold GzReadM.gz_rhinv in H0.
  destruct H0 as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19).
  unfold GzReadM.gz_rhinv. gzred. rewrite H1, Z.eqb_refl.
  split; [reflexivity|]. split; [left; reflexivity|]. split; [exact H3|]. split; [lia|]. split; [intros; lia|].
  split; [lia|]. split; [intros; lia|]. split; [lia|]. split; [left; reflexivity|]. split; [left; reflexivity|].
  split; [left; reflexivity|]. split; [intros Hx; exfalso; unfold LOOK, GZIP in Hx; lia|]. split; [exact H13|].
  split; [exact H14|]. split; [exact H15|]. split; [exact H16|]. split; [exact H17|]. split; [apply in_eq| exact H19].
Qed.

Lemma gz_rhinv_seek_copy : gz_rhinv_seek_copy_stmt.
Proof.
  intros g pos H. pose proof H as H0. unfold GzReadM.gz_rhinv in H0.
  destruct H0 as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19).
  unfold GzReadM.gz_rhinv. gzred.
  split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [lia|]. split; [intros; lia|].
  split; [lia|]. split; [intros; lia|]. split; [lia|]. split; [exact H9|]. split; [left; reflexivity|].
  split; [left; reflexivity|]. split; [exact H12|]. split; [exact H13|].
  split; [exact H14|]. split; [exact H15|]. split; [exact H16|]. split; [exact H17|]. split; [apply in_eq| exact H19].
Qed.

Lemma gz_rhinv_seek_tail : gz_rhinv_seek_tail_stmt.
Proof.
  intros g pos H Hle Hmax. pose proof H as H0. unfold GzReadM.gz_rhinv in H0.
  destruct H0 as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19).
  unfold GZ_OFF_MAX in Hmax.
  unfold gz_seek_tail. cbv zeta. rewrite (s64_id (pos - gz_pos g)) by lia. rewrite H1, Z.eqb_refl.
  destruct (Z.gtb_spec (gz_have g) (pos - gz_pos g)) as [Hg|Hg].
  - rewrite (s64_id (pos - gz_pos g - (pos - gz_pos g))) by lia.
    unfold GzReadM.gz_rhinv. gzred.
    split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [lia|].
    split; [intros Hp; destruct (H5 ltac:(lia)) as [Hn Hn2]; lia|].
    split; [exact H6|]. split; [exact H7|]. split; [lia|]. split; [exact H9|]. split; [exact H10|].
    split; [exact H11|]. split; [exact H12|]. split; [exact H13|].
    split; [exact H14|]. split; [exact H15|]. split; [exact H16|]. split; [exact H17|]. split; [exact H18| exact H19].
  - rewrite (s64_id (pos - gz_pos g - gz_have g)) by lia.
    unfold GzReadM.gz_rhinv. gzred.
    split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [lia|]. split; [intros; lia|].
    split; [exact H6|]. split; [exact H7|]. split; [lia|]. split; [exact H9|]. split; [exact H10|].
    split; [exact H11|]. split; [exact H12|]. split; [exact H13|].
    split; [exact H14|]. split; [exact H15|]. split; [exact H16|]. split; [exact H17|]. split; [exact H18| exact H19].
Qed.

Lemma gz_wokw_seek_tail : gz_wokw_seek_tail_stmt.
Proof.
  intros g pos Hm [Hw Hx] Hle Hmax. unfold GZ_OFF_MAX in Hmax.
  unfold gz_seek_tail. cbv zeta. rewrite (s64_id (pos - gz_pos g)) by lia.
  replace (gz_mode g =? GZ_READ) with false by (rewrite Hm; reflexivity).
  cbn [snd]. unfold GzWriteRun.gz_wokw, GzWriteRun.gz_wokx, GzWrite_m.gz_wok in *. gzred.
  destruct Hw as (W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9 & W10).
  split; [| exact Hx].
  split; [exact W1|]. split; [exact W2|]. split; [exact W3|]. split; [exact W4|]. split; [lia|].
  split; [exact W6|]. split; [exact W7|]. split; [exact W8|]. split; [exact W9| exact W10].
Qed.
