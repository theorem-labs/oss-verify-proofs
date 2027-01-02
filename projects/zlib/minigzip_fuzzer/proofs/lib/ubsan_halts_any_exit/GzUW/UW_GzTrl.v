
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
(* reloc_lits: moved to the unpatched link (take-Pgziou14) *)
(** * GzUW.UW_GzTrl — deflate()'s gzip trailer at wrap 2 on the patched UBSan link (U-B2 row 13, learnings-courier,
    2026-10-22)

    The U twin of GzW.DeflGzTrl.  At Z_FINISH after the last block (0x20898): with wrap 2 (0x208b8), the four bytes of
    strm->adler (the crc32) and of strm->total_in, least significant first, each a put_byte behind UBSan's pointer
    checks (trap 0x20ad0), then (0x20a98, shared with the zlib trailer) flush_pending, wrap = -wrap, and Z_STREAM_END
    when nothing is pending (Deflate.deflate_trailer).  [defl_fing3] joins this arm to U/Zg_defl_fin's wrap <> 2 arm
    ([defl_fing]).  The model lemmas are DeflGzTrl's. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_kit Z_defl_model.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Z_drep Z_dkit Z_trees_iface Z_defl_iface Z_slow_model Z_slow_kit
  Z_defl_kit Z_putmsb Z_flushpend Z_tr_kit Z_ukit Zg_defl_fin.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel
  FillWinModel DeflateSafe.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import Usegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** the trailer bytes, flat *)
Definition gztrl_pb (s : deflate_state) : arr :=
  let a := cs_adler (ds_strm s) in let t := cs_total_in (ds_strm s) in
  arr_set (arr_set (arr_set (arr_set (arr_set (arr_set (arr_set (arr_set (ds_pending_buf s)
    (ds_pending s) (wrap8 (Z.land a 255)))
    (ds_pending s + 1) (wrap8 (Z.land (Z.shiftr a 8) 255)))
    (ds_pending s + 1 + 1) (wrap8 (Z.land (Z.shiftr a 16) 255)))
    (ds_pending s + 1 + 1 + 1) (wrap8 (Z.land (Z.shiftr a 24) 255)))
    (ds_pending s + 1 + 1 + 1 + 1) (wrap8 (Z.land t 255)))
    (ds_pending s + 1 + 1 + 1 + 1 + 1) (wrap8 (Z.land (Z.shiftr t 8) 255)))
    (ds_pending s + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 (Z.land (Z.shiftr t 16) 255)))
    (ds_pending s + 1 + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 (Z.land (Z.shiftr t 24) 255)).

Definition put_gztrl (s : deflate_state) : deflate_state :=
  set_pending (set_pending_buf s (gztrl_pb s)) (ds_pending s + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1).

Lemma gztrl_chain : forall s,
  (let st := ds_strm s in
   let a := cs_adler st in let t := cs_total_in st in
   let s := put_byte s (Z.land a 255) in
   let s := put_byte s (Z.land (Z.shiftr a 8) 255) in
   let s := put_byte s (Z.land (Z.shiftr a 16) 255) in
   let s := put_byte s (Z.land (Z.shiftr a 24) 255) in
   let s := put_byte s (Z.land t 255) in
   let s := put_byte s (Z.land (Z.shiftr t 8) 255) in
   let s := put_byte s (Z.land (Z.shiftr t 16) 255) in
   put_byte s (Z.land (Z.shiftr t 24) 255)) = put_gztrl s.
Proof. intros s. destruct s. reflexivity. Qed.

Lemma gzip_trailer_eq : forall s, ds_wrap s = 2 ->
  deflate_trailer s =
  (let s1 := flush_pending (put_gztrl s) in
   let s2 := if 0 <? ds_wrap s1 then set_wrap s1 (- ds_wrap s1) else s1 in
   (s2, if negb (ds_pending s2 =? 0) then Z_OK else Z_STREAM_END)).
Proof.
  intros s W2. rewrite <- gztrl_chain. unfold deflate_trailer. rewrite W2. cbv zeta. reflexivity.
Qed.

(** a stored byte is the low byte of the register *)
Lemma byte_lo : forall x, x mod 2^8 = wrap8 (Z.land x 255) mod 2^8.
Proof.
  intros x. unfold wrap8. change 255 with (Z.ones 8). rewrite !Z.land_ones by lia. rewrite !Z.mod_mod by lia. reflexivity.
Qed.

Ltac pbs ARR A idx v RNG := lazymatch type of ARR with u8arr _ _ _ (av8 ?a ?n) => pb_store ARR a n A idx v RNG end.

(** the window / prev / head blocks apart from the state and the pending buffer, for [tr_groups] *)
Ltac ta_seps_g LAY :=
  pose proof (lo_sw _ LAY) as SEPsw; pose proof (lo_sp _ LAY) as SEPsp; pose proof (lo_sh _ LAY) as SEPsh;
  pose proof (lo_wb _ LAY) as SEPwb; pose proof (lo_pb _ LAY) as SEPpb; pose proof (lo_hb _ LAY) as SEPhb;
  unfold apart in SEPsw, SEPsp, SEPsh, SEPwb, SEPpb, SEPhb;
  unfold_ds_sizes_in SEPsw; unfold_ds_sizes_in SEPsp; unfold_ds_sizes_in SEPsh;
  unfold_ds_sizes_in SEPwb; unfold_ds_sizes_in SEPpb; unfold_ds_sizes_in SEPhb.

Section TRL.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : defl_ctx L inp rest0 lo r me.
Hypothesis HTFB : tr_flush_bits_stmt.

Lemma defl_fing_gz : forall (Q : machine_state -> Prop) (X : deflate_state),
  (flush = 0 \/ flush = 4 \/ flush = 5) -> ds_wrap X = 2 ->
  (flush = 4 ->
   0 <= ds_pending X /\ ds_pending X + 8 <= 65536 /\ 0 <= cs_adler (ds_strm X) < 2^64
   /\ 0 <= cs_total_in (ds_strm X) < 2^64 /\ ds_lit_bufsize X = 16384
   /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ fp_ok (put_gztrl X)
   /\ ds_wrap (flush_pending (put_gztrl X)) = 2 /\ 0 <= ds_pending (flush_pending (put_gztrl X)) < 2^64
   /\ Box (length (cs_out_rev (ds_strm (flush_pending (put_gztrl X)))) <= length rest0)%nat) ->
  (flush <> 4 -> DKE L rest0 lo r F fc me Q (wz 0) X) ->
  (flush = 4 -> ds_pending (flush_pending (put_gztrl X)) = 0 ->
   DKE L rest0 lo r F fc me Q (wz 1) (set_wrap (flush_pending (put_gztrl X)) (- ds_wrap (flush_pending (put_gztrl X))))) ->
  (flush = 4 -> ds_pending (flush_pending (put_gztrl X)) <> 0 ->
   DKE L rest0 lo r F fc me Q (wz 0) (set_wrap (flush_pending (put_gztrl X)) (- ds_wrap (flush_pending (put_gztrl X))))) ->
  DKS L flush rest0 lo r F fc me Q (symaddr (Symbols.Ubsan.s_deflate + 0xfec)%Z) X.
Proof using HTFB CTX inp.
  intros Q X HFL W2 TRL KOK KT1 KT0. unfold DKS. intros until m'. intros DI.
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp. apply box in SP16.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  unfold deflR. unfold DKE, Z_DEFL_EPI in KOK, KT1, KT0.
  zs. zstep. if_cases KF; zify_cond KF; rewrite ?unsigned_lit in KF by lia.
  2:{ zs. zstep. eapply (KOK ltac:(lia)). exact DI. }
  assert (F4 : flush = 4) by lia. specialize (KT1 F4). specialize (KT0 F4).
  destruct (TRL F4) as (RP0 & RP8 & RAD & RTI & LBS & RAO & FPOK & EWR & RPF & ROOMF). clear KOK TRL.
  destruct DI as (DR & DOUT & ROOM & (j0 & FR) & STK & MU & WM & MI).
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1].
  open_zs ZS. open_A GA. open_pend Gpend. pose proof (ln_pend _ LENS) as Lpend.
  lay_open LAY. below_open BEL. pose proof IO as I0. io_open I0.
  pose proof (lo_sb _ LAY) as SEPb. unfold apart in SEPb. unfold_ds_sizes_in SEPb.
  unfold defl_frame in FR. unfold defl_W in MU.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + 65536)] m') as MUf. pose proof (wmono_refl usegs m') as WMf.
  remember (cs_adler (ds_strm X)) as a eqn:Ea. remember (cs_total_in (ds_strm X)) as t eqn:Et.
  assert (Ra1 : 0 <= Z.shiftr a 8 < 2^64) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  assert (Ra2 : 0 <= Z.shiftr a 16 < 2^64) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  assert (Ra3 : 0 <= Z.shiftr a 24 < 2^64) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  assert (Rt1 : 0 <= Z.shiftr t 8 < 2^64) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  assert (Rt2 : 0 <= Z.shiftr t 16 < 2^64) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  assert (Rt3 : 0 <= Z.shiftr t 24 < 2^64) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  (* wrap = 2: neither <= 0 nor the zlib trailer *)
  zs. rewrite W2. zstep. closed_br.
  zs. zs. zstep. closed_br.
  (* the crc32, least significant byte first *)
  do 5 zs. gF. zs2. zs2. zs2. gX. gF.
  pbs Gpend (dl_Ab L) (ds_pending X) (wrap8 (Z.land a 255)) ltac:(rewrite unsigned_lit by lia; exact (byte_lo a)).
  do 6 zs. gF. zs2. zs2. zs2. gX. gF. zs.
  pbs Gpend (dl_Ab L) (ds_pending X + 1) (wrap8 (Z.land (Z.shiftr a 8) 255))
      ltac:(rewrite unsigned_lit by lia; exact (byte_lo (Z.shiftr a 8))).
  do 6 zs. gF. zs2. zs2. zs2. gX. gF. zs.
  pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1) (wrap8 (Z.land (Z.shiftr a 16) 255))
      ltac:(rewrite unsigned_lit by lia; exact (byte_lo (Z.shiftr a 16))).
  do 6 zs. gF. zs2. zs2. zs2. gX. gF. zs.
  pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1) (wrap8 (Z.land (Z.shiftr a 24) 255))
      ltac:(rewrite unsigned_lit by lia; exact (byte_lo (Z.shiftr a 24))).
  (* total_in, least significant byte first *)
  do 6 zs. gF. zs2. zs2. zs2. gX. gF.
  pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1 + 1) (wrap8 (Z.land t 255))
      ltac:(rewrite unsigned_lit by lia; exact (byte_lo t)).
  do 6 zs. gF. zs2. zs2. zs2. gX. gF. zs.
  pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1 + 1 + 1) (wrap8 (Z.land (Z.shiftr t 8) 255))
      ltac:(rewrite unsigned_lit by lia; exact (byte_lo (Z.shiftr t 8))).
  do 6 zs. gF. zs2. zs2. zs2. gX. gF. zs.
  pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 (Z.land (Z.shiftr t 16) 255))
      ltac:(rewrite unsigned_lit by lia; exact (byte_lo (Z.shiftr t 16))).
  do 6 zs. gF. zs2. zs2. zs2. gX. gF. zs.
  pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 (Z.land (Z.shiftr t 24) 255))
      ltac:(rewrite unsigned_lit by lia; exact (byte_lo (Z.shiftr t 24))).
  name_mem mB.
  ta_seps_g LAY. tr_groups MUf WMf. subst a t.
  (* every disjunction left in context multiplies each later lia's case split *)
  clear SEPsw SEPsp SEPsh SEPwb SEPpb SEPhb SEPb.
  assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -64)) = bv_unsigned (r_sp r) + -64) by (apply unsigned_lit; lia).
  assert (DR4 : DREP mB L (put_gztrl X)).
  { split.
    - unfold put_gztrl. dsred. do 4 eexists. exact ZS.
    - unfold put_gztrl.
      constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt
                   | exact Gbt| exact Gblc| exact Gheap| exact Gdep| exact Gwin| exact Gprev| exact Ghead
                   | unfold dpend; dsred; exact Gpend| unfold gztrl_pb; close_lens_set LENS | exact LAY1]. }
  assert (DOUT4 : dout mB L rest0 (ds_strm (put_gztrl X)))
    by (unfold put_gztrl; dsred; apply (dout_munch _ m' mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia).
  clear ZS GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend MUf WMf.
  (* 0x20a98, shared with the zlib trailer: flush_pending, wrap = -wrap, the return code *)
  zstep. zs. zstep.
  call (flush_pending_spec HTFB L (put_gztrl X) rest0 (zlength inp) lo).
  1:{ exact DR4. } 1:{ exact DOUT4. } 1:{ assumption. } 1:{ rewrite ESP. exact STK. } 1:{ rewrite ESP. lia. }
  1:{ rewrite ESP. below_close. }
  1:{ exact IO. } 1:{ exact FPOK. } 1:{ unfold put_gztrl; dsred; rewrite LBS; reflexivity. }
  1:{ unfold put_gztrl; dsred; exact RAO. } 1:{ exact (unbox _ ROOMF). } 1:{ reflexivity. }
  name_mem mD.
  lazymatch goal with H : stk usegs mD _ _ |- _ => rewrite ?ESP in H; rename H into STKF end.
  lazymatch goal with H : DREP mD L _ |- _ => rename H into DRF end.
  lazymatch goal with H : dout mD L _ _ |- _ => rename H into DOF end.
  lazymatch goal with H : mem_inv usegs mD |- _ => rename H into MIF end.
  clear DR4 DOUT4.
  revert DRF DOF EWR RPF ROOMF KT1 KT0. generalize (flush_pending (put_gztrl X)). intros s2 DRF DOF EWR RPF ROOMF KT1 KT0.
  destruct DRF as [ZSF STF]. destruct STF as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENSF LAYF]. open_A GA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] mD) as MUf. pose proof (wmono_refl usegs mD) as WMf.
  assert (RW2 : - 2^31 <= ds_wrap s2 < 2^31) by lia.
  zs. rewrite EWR. zstep. closed_br. zs. zs. name_mem mE.
  ta_seps_g LAY. pose proof (lo_sb _ LAY) as SEPb. unfold apart in SEPb. unfold_ds_sizes_in SEPb.
  tr_groups MUf WMf.
  clear SEPsw SEPsp SEPsh SEPwb SEPpb SEPhb SEPb.
  assert (DIE : DINV L rest0 lo r me (set_wrap s2 (- ds_wrap s2)) mE).
  { split; [split|].
    - exact ZSF.
    - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENSF | exact LAYF].
    - split; [dsred; apply (dout_munch _ mD mE L rest0 _ DOF ROOMF MUf WMf); cbn [disjoint_from]; slia|].
      split; [exact ROOMF|]. split; [eexists; exact FR|]. split; [exact STKF|]. split; [exact MU|]. split; [exact WM| eassumption]. }
  zs.
  destruct (Z.eq_dec (ds_pending s2) 0) as [P0|PN].
  - rewrite P0. zstep. change (Z.b2z (0 <? 1)) with 1. zstep. eapply (KT1 P0). exact DIE.
  - zstep. replace (ds_pending s2 <? 1) with false by (symmetry; apply Z.ltb_ge; lia). change (Z.b2z false) with 0.
    zstep. eapply (KT0 PN). exact DIE.
Qed.

(** both trailers: U/Zg_defl_fin's [defl_fing] at wrap <> 2, [defl_fing_gz] at wrap 2 *)
Lemma defl_fing3 : forall (Q : machine_state -> Prop) (X : deflate_state),
  (flush = 0 \/ flush = 4 \/ flush = 5) -> - 2 <= ds_wrap X <= 2 ->
  (flush = 4 -> 0 < ds_wrap X -> ds_wrap X <> 2 ->
   0 <= ds_pending X /\ ds_pending X + 4 <= 65536 /\ 0 <= cs_adler (ds_strm X) < 2^64 /\ ds_lit_bufsize X = 16384
   /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ fp_ok (put_adler X)
   /\ ds_wrap (flush_pending (put_adler X)) = ds_wrap X /\ 0 <= ds_pending (flush_pending (put_adler X)) < 2^64
   /\ Box (length (cs_out_rev (ds_strm (flush_pending (put_adler X)))) <= length rest0)%nat) ->
  (flush = 4 -> ds_wrap X = 2 ->
   0 <= ds_pending X /\ ds_pending X + 8 <= 65536 /\ 0 <= cs_adler (ds_strm X) < 2^64
   /\ 0 <= cs_total_in (ds_strm X) < 2^64 /\ ds_lit_bufsize X = 16384
   /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ fp_ok (put_gztrl X)
   /\ ds_wrap (flush_pending (put_gztrl X)) = 2 /\ 0 <= ds_pending (flush_pending (put_gztrl X)) < 2^64
   /\ Box (length (cs_out_rev (ds_strm (flush_pending (put_gztrl X)))) <= length rest0)%nat) ->
  (flush <> 4 -> DKE L rest0 lo r F fc me Q (wz 0) X) ->
  (flush = 4 -> ds_wrap X <= 0 -> DKE L rest0 lo r F fc me Q (wz 1) X) ->
  (flush = 4 -> 0 < ds_wrap X -> ds_wrap X <> 2 -> ds_pending (flush_pending (put_adler X)) = 0 ->
   DKE L rest0 lo r F fc me Q (wz 1) (set_wrap (flush_pending (put_adler X)) (- ds_wrap (flush_pending (put_adler X))))) ->
  (flush = 4 -> 0 < ds_wrap X -> ds_wrap X <> 2 -> ds_pending (flush_pending (put_adler X)) <> 0 ->
   DKE L rest0 lo r F fc me Q (wz 0) (set_wrap (flush_pending (put_adler X)) (- ds_wrap (flush_pending (put_adler X))))) ->
  (flush = 4 -> ds_wrap X = 2 -> ds_pending (flush_pending (put_gztrl X)) = 0 ->
   DKE L rest0 lo r F fc me Q (wz 1) (set_wrap (flush_pending (put_gztrl X)) (- ds_wrap (flush_pending (put_gztrl X))))) ->
  (flush = 4 -> ds_wrap X = 2 -> ds_pending (flush_pending (put_gztrl X)) <> 0 ->
   DKE L rest0 lo r F fc me Q (wz 0) (set_wrap (flush_pending (put_gztrl X)) (- ds_wrap (flush_pending (put_gztrl X))))) ->
  DKS L flush rest0 lo r F fc me Q (symaddr (Symbols.Ubsan.s_deflate + 0xfec)%Z) X.
Proof using HTFB CTX inp.
  intros Q X HFL RW TRL1 TRL2 KOK KEND K11 K10 K21 K20.
  destruct (Z.eq_dec (ds_wrap X) 2) as [W2|W2].
  - apply defl_fing_gz; [exact HFL| exact W2| intros F4; exact (TRL2 F4 W2)| exact KOK
                        | intros F4; exact (K21 F4 W2)| intros F4; exact (K20 F4 W2)].
  - apply (defl_fing L flush inp rest0 lo r F fc me CTX HTFB Q X HFL RW W2);
      [intros F4 WP; exact (TRL1 F4 WP W2)| exact KOK| exact KEND
      | intros F4 WP; exact (K11 F4 WP W2)| intros F4 WP; exact (K10 F4 WP W2)].
Qed.

End TRL.
