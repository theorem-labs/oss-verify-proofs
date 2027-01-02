(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* For each allocator (W5AC/ZAllocator.v). *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* [N4a]                     c14
  W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_inffastA_copy.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (10) *)
(* w5a-carry (            ):
  A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_inffastA_copy.v, source md5
  , mover md5                                  *)
(* reloc-w5rta 1ae6a697257f8a2a9459d41f11a5cc6e *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.Bytes ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_infl_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_infl_pure2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Z_infl_defs2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_infl_c_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_infl_c_tab.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Zg_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_infl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_inffast_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_inffast_copy.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.InflateArms ubsan_halts.Z.Inflate ubsan_halts.Z.InflateFast
  ubsan_halts.Z.InffastModel ubsan_halts.Z.InffastCtx ubsan_halts.Z.InffastSafe ubsan_halts.Z.InffastMem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceVI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_ienv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_iimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_c_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_inffastA_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.Zg_adler32_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Zg_inffast_defs (ffsave, mkFS, fs_ra, fs_x8, fs_x9, fs_x18, fs_x19, fs_x20, fs_x21, fs_x22, fs_x23, fs_x24, fs_x25, fs_x26, fs_x27).
Import Zg_inffast_copy (srcn, srcn_succ, srcn_le, OBT, obt_step, icset_outbuf_twice, ic_outbuf_set).
Import Z_infl_c_pure.

Definition ffromA (X : ictx) (fr : fromptr) : Z := faddr (il_Aw (ix_L X)) (il_NO (ix_L X)) fr.
Lemma ffromA_succ : forall X fr, ffromA X (from_succ fr) = ffromA X fr + 1.
Proof. intros X [i|j]; cbn; unfold ffromA; cbn; lia. Qed.
Lemma ffromA_add : forall X fr k, ffromA X (fr_add fr k) = ffromA X fr + Z.of_nat k.
Proof. intros X fr k. unfold ffromA. apply faddr_add. Qed.

Ltac sh_fact ACC a RS OK BB :=
  let b := fresh "b" in let SB := fresh "SB" in
  destruct (ACC 0 ltac:(lia)) as (b & SB & OK); rewrite Z.add_0_r in SB, OK;
  assert (BB : 0 <= bv_unsigned b < 8) by (pose proof (bv_unsigned_in_range 8 b); destruct OK as [?H|?H]; lia);
  pose proof (u8ro_read asegs _ _ [b] 0 b (Z_to_bv 64 (Z.shiftr a 3 + SHB)) SB eq_refl ltac:(lia)
                ltac:(unfold wa, shad; f_equal; rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; lia)) as RS;
  clear SB.

Ltac sh_load RS := zs; zs; zs; clear RS; rewrite (sxb_small _) by lia.

Ltac join n PC :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_infl_c_kitA.with_regs ltac:(fun x1 x2 x3
    x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
    lazymatch goal with |- evt ?sg ?Q (MS _ ?F _ ?fc ?rv ?mm ?ro) =>
      let f := Zg_adler32_kitA.mkR_lam n x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 in
      let R := fresh "REST" in
      enough (R : forall y : word, evt sg Q (MS (f y) F (Z_to_bv 64 PC) fc rv mm ro)); [ | intros ?; cbv beta ] end).
Ltac use_rest := lazymatch goal with R : forall y : word, evt _ _ _ |- _ => apply R end.

Ltac sh_cases OK :=
  let G0 := fresh "G" in let G1 := fresh "G" in let G2 := fresh "G" in
  destruct OK as [G0 | [G1 G2]]; [ ifF; use_rest | ifT; zs; zs; rewrite land7 by lia; ifT_s; use_rest ].

Ltac sh_br OK BB n PC := join n PC; [zs; sh_cases OK; clear OK BB | clear OK BB].

Section RTS.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Section CP.
Variables (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (r : iregs) (sv : ffsave) (F : bvmap 5 word) (fc : fcsr0).
Let L := ix_L X.
Let xx := ffx_of s c r.

Definition ffc_cells (v0 : word) : list cell :=
  ff_frame_cellsA X s c r sv v0 (wz (Z.shiftr (il_S L) 3 + SHB)) (wz (Z.shiftr (il_S L + 32) 3 + SHB)) (wz (il_S L + 24)).
Definition FRMC (v0 : word) (m : mem) : Prop := rw_cells asegs m (ff_spA X) (ffc_cells v0).

Definition OUTA (ob : arr) (out : Z) (m : mem) : Prop := u8arr asegs m (il_NO (ix_L X)) (iout_bytes (ix_rest0 X) (icset_outbuf c ob) out).

Definition CPSA : Prop :=
  ix_ok X /\ (is_window_blk s <> None -> ix_hasw X = true) /\ (is_window_blk s <> None -> arr_len (is_window s) = iwsz s)   (* [N4a] *)
  /\ (forall i, 0 <= i < arr_len (is_window s) -> 0 <= arr_get (is_window s) i < 256)
  /\ Z.of_nat (length (ix_rest0 X)) < 2^31
  /\ is_wbits s = ix_wb X   (* [N4a] *)
  /\ out_live X.   (* n = 0: inflate_fast's room is a live chunk (a frame-slot room is shorter than 258 bytes) *)

Lemma ART_ffWl : forall (me m : mem), ix_ok X -> IΣ RT X Σ -> ART RT Σ me -> munch (ffWl X) me m -> wmono asegs me m -> ART RT Σ m.
Proof.
  intros me m XO HS HA MU WM. apply (ART_ffWA RT AF X Σ me m XO HS HA); [| exact WM].
  eapply munch_weaken; [| exact MU]. intros x Hx. apply ffWl_sub; [| exact Hx]. pose proof (xo_stack _ XO). unfold ff_spA. lia.
Qed.

Lemma out_acc1 : forall (m : mem) o, out_live X -> IΣ RT X Σ -> ART RT Σ m -> 0 <= o < Z.of_nat (length (ix_rest0 X)) -> acc asegs m (il_NO (ix_L X) + o) 1.
Proof.
  intros m o (q & l & INq & Q1 & Q2) (LV & _) HA Ho. rewrite <- LV in INq.
  apply (acc_sub asegs m q l); [exact (proj2 (af_acc_live RT AF Σ m q l HA INq))| lia| lia].
Qed.

Lemma src_acc1 : forall (m : mem) out fr n, CPSA -> IΣ RT X Σ -> ART RT Σ m -> srcn s out fr n -> 1 <= n ->
  out <= Z.of_nat (length (ix_rest0 X)) -> acc asegs m (ffromA X fr) 1.
Proof.
  intros m out fr n (XO & Whas & Wlen & Bwin & R31 & Cwb & OLV) HS HA SR Hn Ho. destruct fr as [i|j]; cbn in SR; unfold ffromA; cbn [faddr].
  - destruct SR as (NWB & Hi & Hin). pose proof (ix_win_live RT X Σ XO HS (Whas NWB)) as INw.
    unfold iwsz in Hin; rewrite Cwb in Hin.   (* [N4a] *)
    apply (acc_sub asegs m (il_Aw (ix_L X)) (2 ^ ix_wb X)); [exact (proj2 (af_acc_live RT AF Σ m _ _ HA INw))| lia| lia].
  - apply (out_acc1 m j); [exact OLV| exact HS| exact HA| lia].
Qed.

Lemma ff_src_readA : forall ob out fr n (me m : mem) a,
  CPSA -> OUTA ob out m -> iwin asegs me (ix_L X) s -> munch (ffWl X) me m -> wmono asegs me m ->
  0 <= out <= Z.of_nat (length (ix_rest0 X)) -> OBT ob out -> srcn s out fr n -> 1 <= n -> a = wa (ffromA X fr) ->
  ov_read_bytes asegs m a 1 = Some [Z_to_bv 8 (fval (is_window s) ob fr)] /\ 0 <= fval (is_window s) ob fr < 256.
Proof.
  intros ob out fr n me m a (XO & Whas & Wlen & Bwin & R31 & Cwb & OLV) OUT Gwin MUf WMf Hout HOBT SR Hn ->.
  destruct fr as [i|j]; cbn [fval]; cbn in SR.
  - destruct SR as (NWB & Hi & Hin). pose proof (Whas NWB) as HASW. pose proof (xo_win _ XO HASW) as XW. pose proof (xo_ow _ XO HASW) as OW.
    pose proof (xo_stack _ XO) as XSt. unfold
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in OW.
    apply (iwin_munch asegs me m (ix_L X) s (ffWl X)) in Gwin; [| exact MUf | intros _; unfold ffWl, ff_spA, iwsz; rewrite Cwb; cbn [disjoint_from]; lia ].   (* [N4a] *)
    unfold iwin in Gwin. destruct (is_window_blk s) eqn:EWB; [|exfalso; apply NWB; reflexivity].
    pose proof (Wlen NWB) as WL.
    assert (RB : 0 <= arr_get (is_window s) i < 256) by (apply Bwin; lia). split; [|exact RB].
    apply (u8arr_read asegs m (il_Aw (ix_L X)) (av8 (is_window s) (iwsz s)) i); [exact Gwin| apply av8_nth; lia| lia| unfold ffromA; cbn; reflexivity].   (* [N4a] *)
  - assert (RB : 0 <= arr_get ob j < 256) by (apply HOBT; lia). split; [|exact RB].
    apply (u8arr_read asegs m (il_NO (ix_L X)) (iout_bytes (ix_rest0 X) (icset_outbuf c ob) out) j); [exact OUT| | lia| unfold ffromA; cbn; reflexivity].
    rewrite (Z_infl_defs2.iout_bytes_nth (ix_rest0 X) (icset_outbuf c ob) out j) by lia. reflexivity.
Qed.

Lemma ffromA_range : forall out fr n, CPSA -> srcn s out fr n -> 0 <= n -> out + n <= Z.of_nat (length (ix_rest0 X)) ->
  0 < ffromA X fr /\ ffromA X fr + n <= ix_lo X.
Proof.
  intros out fr n (XO & Whas & Wlen & Bwin & R31 & Cwb & OLV) SR Hn Hon. destruct fr as [i|j]; cbn in SR; unfold ffromA; cbn [faddr].
  - destruct SR as (NWB & Hi & Hin). pose proof (xo_win _ XO (Whas NWB)). unfold iwsz in Hin. rewrite Cwb in Hin. lia.   (* [N4a] *)
  - pose proof (xo_no _ XO). lia.
Qed.

Definition FFCA (fin hold bits : Z) (pc : Z) (x1 x6 x7 x8 x10 x11 x13 x15 x16 x17 x18 x21 x28 x29 x30 : word) (m : mem) : machine_state :=
  MS (mkR x1 (wz (ff_spA X)) (ix_gp X) (ix_tp X) (wz (-1)) x6 x7 x8 (wz SHB) x10 x11 (wz (il_S L)) x13
          (wz (il_NI L + fin)) x15 x16 x17 x18 (wz (il_As L)) (wz (x_lmask xx)) x21
          (wz hold) (wz bits) (wz (cp_addr haII L (is_distcode s))) (wz (cp_addr haII L (is_lencode s)))
          (wz (il_NO L + x_end xx)) (wz (il_NI L + x_last xx)) x28 x29 x30 (wz 2))
     F (wz pc) fc None m (seg_rom asegs).

Lemma FFCA_intro : forall fin hold bits pc y1 y6 y7 y8 y10 y11 y13 y15 y16 y17 y18 y21 y28 y29 y30
    x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 m,
  x1 = y1 -> x6 = y6 -> x7 = y7 -> x8 = y8 -> x10 = y10 -> x11 = y11 -> x13 = y13 -> x15 = y15 -> x16 = y16 -> x17 = y17 -> x18 = y18 ->
  x21 = y21 -> x28 = y28 -> x29 = y29 -> x30 = y30 ->
  x2 = wz (ff_spA X) -> x3 = ix_gp X -> x4 = ix_tp X -> x5 = wz (-1) -> x9 = wz SHB -> x12 = wz (il_S (ix_L X)) ->
  x14 = wz (il_NI (ix_L X) + fin) -> x19 = wz (il_As (ix_L X)) -> x20 = wz (x_lmask xx) -> x22 = wz hold -> x23 = wz bits ->
  x24 = wz (cp_addr haII (ix_L X) (is_distcode s)) -> x25 = wz (cp_addr haII (ix_L X) (is_lencode s)) ->
  x26 = wz (il_NO (ix_L X) + x_end xx) -> x27 = wz (il_NI (ix_L X) + x_last xx) -> x31 = wz 2 ->
  MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz pc) fc None m (seg_rom asegs)
  = FFCA fin hold bits pc y1 y6 y7 y8 y10 y11 y13 y15 y16 y17 y18 y21 y28 y29 y30 m.
Proof. intros. subst. reflexivity. Qed.

Definition w3_postA (hold bits fin : Z) (obF : arr) (outF : Z) (me : mem) : machine_state -> Prop :=
  fun ms' => exists x1 x6 x10 x11 x13 x15 x16 x21 v0 m',
    ms' = FFLA X s c r F fc (mkF fin outF hold bits 0 0 0 (FOut 0) obF) PA_FF_COND x1 x6 x10 x11 x13 x15 x16 x21 m'
    /\ munch (ffWl X) me m' /\ wmono asegs me m' /\ mem_inv asegs m'
    /\ FRMC v0 m' /\ OUTA obF outF m' /\ OBT obF outF.
End CP.
End RTS.

Ltac out_write OUT LOB ob out v :=
  let OUT2 := fresh "OUT" in
  lazymatch type of OUT with
  | u8arr _ ?m (il_NO (ix_L ?X)) (iout_bytes _ (icset_outbuf ?c _) _) =>
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ ?a ?bs) _) =>
        replace (write_to_mem m a bs) with (write_to_mem m (wa (il_NO (ix_L X) + out)) bs) by (f_equal; unfold wa; word_eq_tac) end;
      pose proof (u8arr_write asegs m (il_NO (ix_L X)) _ out (Z_to_bv 8 v) OUT ltac:(rewrite LOB; lia)) as OUT2; clear OUT;
      store_done;
      rewrite Z_infl_defs.iout_bytes_store in OUT2 by (rewrite ?ic_outbuf_set, ?arr_len_set; lia);
      rewrite icset_outbuf_twice, ic_outbuf_set in OUT2;
      clear LOB;
      pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) (icset_outbuf c (arr_set ob out v)) (out + 1) ltac:(lia)) as LOB;
      apply (f_equal Z.of_nat) in LOB;
      rename OUT2 into OUT
  end.

Ltac cp_rd HS OUT Gwin MUf WMf HOBT SR fr ob out n ae RD RV :=
  lazymatch goal with X : ictx, s : inflate_state, c : icall |- evt _ _ (MS _ _ _ _ _ ?m _) =>
    destruct (ff_src_readA X s c ob out fr n _ m (wa ae) HS OUT Gwin MUf WMf ltac:(lia) HOBT SR ltac:(lia)
                ltac:(unfold wa; first [ f_equal; lia | f_equal; rewrite ?ffromA_succ, ?ffromA_add; cbn [Z.of_nat Pos.to_nat Pos.iter_op Nat.add]; lia
                                        | unfold ffromA; cbn [faddr from_succ]; word_eq_tac ])) as [RD RV]
  end.

Ltac cp_ld RD RV := zs; cbv beta; rewrite (bv8_small _ RV); clear RD.

Ltac cp_st OUT LOB ob out v RV :=
  let SOK := fresh "SOK" in
  lazymatch goal with X : ictx, c : icall |- evt _ _ (MS _ _ _ _ _ ?m _) =>
    pose proof (u8arr_store_ok asegs m (il_NO (ix_L X)) _ out (wa (il_NO (ix_L X) + out)) OUT ltac:(rewrite LOB; lia) eq_refl) as SOK;
    zs; rewrite le1_wz_byte by exact RV;
    out_write OUT LOB ob out v; try clear SOK
  end.

Section RTS2.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Section W3.
Variables (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (r : iregs) (sv : ffsave) (F : bvmap 5 word) (fc : fcsr0).

Local Ltac w3_open HS HSg XO :=
  pose proof HS as (XO & Whas & Wlen & Bwin & R31 & Cwb & OLV); ix_openk XO; pose proof HSg as (LV & FRS & SP0).

Lemma ffA_w3t : forall fr ob out len hold bits fin obF outF sv0 (x10 x11 x13 x15 x16 x17 x21 x29 : word) (me m : mem),
  CPSA X s -> IΣ RT X Σ -> ART RT Σ me -> iwin asegs me (ix_L X) s -> munch (ffWl X) me m -> wmono asegs me m ->
  FRMC X s c r sv sv0 m -> OUTA X c ob out m -> mem_inv asegs m ->
  0 <= out -> out + len <= Z.of_nat (length (ix_rest0 X)) -> (len = 1 \/ len = 2) -> arr_len ob = Z.of_nat (length (ix_rest0 X)) ->
  OBT ob out -> srcn s out fr len ->
  0 <= hold < 2^64 -> 0 <= bits < 2^64 -> 0 <= fin <= arr_len (ix_input X) ->
  obF = cblit (is_window s) fr ob out (Z.to_nat len) -> outF = out + len ->
  evt asegs (w3_postA X s c r sv F fc hold bits fin obF outF me)
    (FFCA X s c r F fc fin hold bits 0xa6c60 (wz (il_S (ix_L X) + 8)) (wz (ffromA X fr)) (wz (il_NO (ix_L X) + out)) (wz len) x10 x11 x13 x15 x16 x17
          (wz (Z.shiftr (il_S (ix_L X)) 3 + SHB)) x21 (wz (il_S (ix_L X) + 32)) x29 (wz (Z.shiftr (il_S (ix_L X) + 8) 3 + SHB)) m).
Proof.
  intros fr ob out len hold bits fin obF outF sv0 x10 x11 x13 x15 x16 x17 x21 x29 me m HS HSg HA Gwin MU WM FRM OUT MI Ho Hol Hlen Lob HOBT SR Rh Rb Rfin EobF EoutF.
  w3_open HS HSg XO.
  unfold FFCA, FRMC, ffc_cells, ff_frame_cellsA, OUTA in *. unfold ff_spA in *.
  pose proof (ffromA_range X s out fr len HS SR ltac:(lia) ltac:(lia)) as RFR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) (icset_outbuf c ob) out ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (xo_win _ XO) as XW.
  assert (AM : forall m', munch (ffWl X) me m' -> wmono asegs me m' -> ART RT Σ m') by (intros m' MU' WM'; exact (ART_ffWl RT AF X Σ me m' XO HSg HA MU' WM')).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR0. unfold SHB, K_HIGH_SHADOW_hi in SR0.
  unfold ffWl, ff_spA in MU, AM.
  subst obF outF.

  pose proof (src_acc1 RT AF X Σ s _ out fr len HS HSg (AM _ MU WM) SR ltac:(lia) ltac:(lia)) as ACC.
  sh_fact ACC (ffromA X fr) RS OK BB. clear ACC.
  sh_load RS.
  sh_br OK BB 11 0xa6c70.
  pose proof (out_acc1 RT AF X Σ _ out OLV HSg (AM _ MU WM) ltac:(lia)) as ACC.
  sh_fact ACC (il_NO (ix_L X) + out) RS OK BB. clear ACC.
  sh_load RS.
  cp_rd HS OUT Gwin MU WM HOBT SR fr ob out len (ffromA X fr) RD RV. cp_ld RD RV.
  sh_br OK BB 13 0xa6c84.
  set (v0 := fval (is_window s) ob fr) in *.
  zs. cp_st OUT LOB ob out v0 RV.
  pose proof (obt_step ob out v0 HOBT ltac:(lia) RV) as OBT1.
  zs. br_cases K.
  -
    assert (E1 : len = 1) by lia. subst len.
    zs. zs. zs. zs.
    apply evt_done. unfold w3_postA. do 10 eexists.
    split; [eapply FFLA_intro; cbn [f_hold f_in f_out f_bits]; unfold ff_spA; Zg_inffast_defs.ffreg|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|].
    split; [unfold FRMC, ffc_cells, ff_frame_cellsA, ff_spA; exact FRM|].
    subst v0. cbn [Z.to_nat Pos.to_nat Pos.iter_op Nat.add cblit]. split; [exact OUT| exact OBT1].
  - assert (E2 : len = 2) by lia. subst len.
    pose proof (srcn_succ s out fr 2 SR ltac:(lia)) as SR1.

    zs.
    pose proof (src_acc1 RT AF X Σ s _ (out + 1) (from_succ fr) 1 HS HSg (AM _ MU WM) SR1 ltac:(lia) ltac:(lia)) as ACC. rewrite ffromA_succ in ACC.
    sh_fact ACC (ffromA X fr + 1) RS OK BB. clear ACC.
    sh_load RS.
    sh_br OK BB 11 0xa6ca4.
    pose proof (out_acc1 RT AF X Σ _ (out + 1) OLV HSg (AM _ MU WM) ltac:(lia)) as ACC.
    sh_fact ACC (il_NO (ix_L X) + out + 1) RS OK BB. clear ACC.
    sh_load RS.
    cp_rd HS OUT Gwin MU WM OBT1 SR1 (from_succ fr) (arr_set ob out v0) (out + 1) 1 (ffromA X fr + 1) RD RV0. cp_ld RD RV0.
    zs. zs.
    sh_br OK BB 13 0xa6cc0.
    set (v1 := fval (is_window s) (arr_set ob out v0) (from_succ fr)) in *.
    zs. cp_st OUT LOB (arr_set ob out v0) (out + 1) v1 RV0.
    pose proof (obt_step _ _ v1 OBT1 ltac:(rewrite arr_len_set; lia) RV0) as OBT2.
    replace (out + 1 + 1) with (out + 2) in OUT, OBT2 by lia.
    zs. zs. zs.
    apply evt_done. unfold w3_postA. do 10 eexists.
    split; [eapply FFLA_intro; cbn [f_hold f_in f_out f_bits]; unfold ff_spA; Zg_inffast_defs.ffreg|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|].
    split; [unfold FRMC, ffc_cells, ff_frame_cellsA, ff_spA; exact FRM|].
    subst v1 v0. cbn [Z.to_nat Pos.to_nat Pos.iter_op Nat.add cblit]. split; [exact OUT| exact OBT2].
Qed.

Local Ltac ffregA :=
  first [ reflexivity | f_equal; lia
        | f_equal; rewrite ?ffromA_add, ?ffromA_succ, ?Z2Nat.id by lia; lia
        | Zg_inffast_defs.ffreg ].

Lemma ffA_w3l : forall k fr0 out0 i fr ob out len hold bits fin obF outF sv0 (x10 x11 x15 x16 x17 x21 x29 : word) (me m : mem),
  CPSA X s -> IΣ RT X Σ -> ART RT Σ me -> iwin asegs me (ix_L X) s -> munch (ffWl X) me m -> wmono asegs me m ->
  FRMC X s c r sv sv0 m -> OUTA X c ob out m -> mem_inv asegs m ->
  ffromA X fr = ffromA X fr0 + i -> out = out0 + i -> 0 <= i -> 0 <= out0 ->
  out + len <= Z.of_nat (length (ix_rest0 X)) -> 3 <= len -> len <= 3 * Z.of_nat k -> arr_len ob = Z.of_nat (length (ix_rest0 X)) ->
  OBT ob out -> srcn s out fr len ->
  0 <= hold < 2^64 -> 0 <= bits < 2^64 -> 0 <= fin <= arr_len (ix_input X) ->
  obF = cblit (is_window s) fr ob out (Z.to_nat len) -> outF = out + len ->
  evt asegs (w3_postA X s c r sv F fc hold bits fin obF outF me)
    (FFCA X s c r F fc fin hold bits 0xa6cec (wz (il_S (ix_L X) + 8)) (wz (ffromA X fr0)) (wz (il_NO (ix_L X) + out0)) (wz len) x10 x11 (wz i) x15 x16 x17
          (wz (Z.shiftr (il_S (ix_L X)) 3 + SHB)) x21 (wz (il_S (ix_L X) + 32)) x29 (wz (Z.shiftr (il_S (ix_L X) + 8) 3 + SHB)) m).
Proof.
  intros k. induction k as [|k IH]; intros fr0 out0 i fr ob out len hold bits fin obF outF sv0 x10 x11 x15 x16 x17 x21 x29 me m
    HS HSg HA Gwin MU WM FRM OUT MI Efr Eout Hi Ho0 Hol H3 Hk Lob HOBT SR Rh Rb Rfin EobF EoutF; [lia|].
  w3_open HS HSg XO.
  unfold FFCA, FRMC, ffc_cells, ff_frame_cellsA, OUTA in *. unfold ff_spA in *.
  pose proof (ffromA_range X s out fr len HS SR ltac:(lia) ltac:(lia)) as RFR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) (icset_outbuf c ob) out ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (xo_win _ XO) as XW.
  assert (AM : forall m', munch (ffWl X) me m' -> wmono asegs me m' -> ART RT Σ m') by (intros m' MU' WM'; exact (ART_ffWl RT AF X Σ me m' XO HSg HA MU' WM')).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR0. unfold SHB, K_HIGH_SHADOW_hi in SR0.
  unfold ffWl, ff_spA in MU, AM.

  zs.
  pose proof (src_acc1 RT AF X Σ s _ out fr len HS HSg (AM _ MU WM) SR ltac:(lia) ltac:(lia)) as ACC.
  sh_fact ACC (ffromA X fr0 + i) RS OK BB. clear ACC.
  sh_load RS. sh_br OK BB 15 0xa6d00.
  zs.
  pose proof (out_acc1 RT AF X Σ _ out OLV HSg (AM _ MU WM) ltac:(lia)) as ACC.
  sh_fact ACC (il_NO (ix_L X) + out0 + i) RS OK BB. clear ACC.
  sh_load RS.
  cp_rd HS OUT Gwin MU WM HOBT SR fr ob out len (ffromA X fr0 + i) RD RV. cp_ld RD RV.
  sh_br OK BB 16 0xa6d18.
  set (v0 := fval (is_window s) ob fr) in *.
  cp_st OUT LOB ob out v0 RV.
  pose proof (obt_step ob out v0 HOBT ltac:(lia) RV) as OBT1.
  pose proof (srcn_succ s out fr len SR ltac:(lia)) as SR1.

  zs.
  pose proof (src_acc1 RT AF X Σ s _ (out + 1) (from_succ fr) (len - 1) HS HSg (AM _ MU WM) SR1 ltac:(lia) ltac:(lia)) as ACC. rewrite ffromA_succ in ACC.
  sh_fact ACC (ffromA X fr0 + i + 1) RS OK BB. clear ACC.
  sh_load RS. sh_br OK BB 15 0xa6d30.
  zs.
  pose proof (out_acc1 RT AF X Σ _ (out + 1) OLV HSg (AM _ MU WM) ltac:(lia)) as ACC.
  sh_fact ACC (il_NO (ix_L X) + out0 + i + 1) RS OK BB. clear ACC.
  sh_load RS.
  cp_rd HS OUT Gwin MU WM OBT1 SR1 (from_succ fr) (arr_set ob out v0) (out + 1) (len - 1) (ffromA X fr0 + i + 1) RD RV0. cp_ld RD RV0.
  sh_br OK BB 16 0xa6d48.
  set (v1 := fval (is_window s) (arr_set ob out v0) (from_succ fr)) in *.
  cp_st OUT LOB (arr_set ob out v0) (out + 1) v1 RV0.
  pose proof (obt_step _ _ v1 OBT1 ltac:(rewrite arr_len_set; lia) RV0) as OBT2.
  pose proof (srcn_succ s (out + 1) (from_succ fr) (len - 1) SR1 ltac:(lia)) as SR2.

  zs.
  pose proof (src_acc1 RT AF X Σ s _ (out + 1 + 1) (from_succ (from_succ fr)) (len - 1 - 1) HS HSg (AM _ MU WM) SR2 ltac:(lia) ltac:(lia)) as ACC. rewrite !ffromA_succ in ACC.
  sh_fact ACC (ffromA X fr0 + i + 2) RS OK BB. clear ACC.
  sh_load RS. sh_br OK BB 15 0xa6d60.
  zs.
  pose proof (out_acc1 RT AF X Σ _ (out + 1 + 1) OLV HSg (AM _ MU WM) ltac:(lia)) as ACC.
  sh_fact ACC (il_NO (ix_L X) + out0 + i + 2) RS OK BB. clear ACC.
  sh_load RS.
  cp_rd HS OUT Gwin MU WM OBT2 SR2 (from_succ (from_succ fr)) (arr_set (arr_set ob out v0) (out + 1) v1) (out + 1 + 1) (len - 1 - 1) (ffromA X fr0 + i + 2) RD RV1. cp_ld RD RV1.
  sh_br OK BB 11 0xa6d78.
  set (v2 := fval (is_window s) (arr_set (arr_set ob out v0) (out + 1) v1) (from_succ (from_succ fr))) in *.
  cp_st OUT LOB (arr_set (arr_set ob out v0) (out + 1) v1) (out + 1 + 1) v2 RV1.
  pose proof (obt_step _ _ v2 OBT2 ltac:(rewrite !arr_len_set; lia) RV1) as OBT3.
  pose proof (srcn_succ s (out + 1 + 1) (from_succ (from_succ fr)) (len - 1 - 1) SR2 ltac:(lia)) as SR3.
  replace (len - 1 - 1 - 1) with (len - 3) in SR3 by lia.
  set (ob3 := arr_set (arr_set (arr_set ob out v0) (out + 1) v1) (out + 1 + 1) v2) in *.
  assert (EobF3 : obF = cblit (is_window s) (from_succ (from_succ (from_succ fr))) ob3 (out + 1 + 1 + 1) (Z.to_nat (len - 3))).
  { subst obF ob3 v0 v1 v2. replace (Z.to_nat len) with (S (S (S (Z.to_nat (len - 3))))) by lia. reflexivity. }
  assert (Lob3 : arr_len ob3 = Z.of_nat (length (ix_rest0 X))) by (subst ob3; rewrite !arr_len_set; exact Lob).
  assert (Efr3 : ffromA X (from_succ (from_succ (from_succ fr))) = ffromA X fr0 + (i + 3)) by (rewrite !ffromA_succ; lia).
  clearbody ob3. clear HOBT OBT1 OBT2 SR SR1 SR2 EobF RV RV0 RV1.

  zs. zs. zs. br_cases K.
  -
    eapply evt_eq; [| eapply (IH fr0 out0 (i + 3) (from_succ (from_succ (from_succ fr))) ob3 (out + 1 + 1 + 1) (len - 3));
      first [exact HS | exact HSg | exact HA | exact Gwin | exact MU | exact WM | exact FRM | exact EobF3 | exact OBT3 | exact SR3 | exact Efr3 | exact Lob3
            | exact OUT | assumption | lia] ].
    eapply FFCA_intro; ffregA.
  -
    zs. zs. zs. zs. br_cases K0.
    +
      eapply evt_eq; [| eapply (ffA_w3t (from_succ (from_succ (from_succ fr))) ob3 (out + 1 + 1 + 1) (len - 3));
        first [exact HS | exact HSg | exact HA | exact Gwin | exact MU | exact WM | exact FRM | exact EobF3 | exact OBT3 | exact SR3 | exact Lob3
              | exact OUT | assumption | lia] ].
      eapply FFCA_intro; ffregA.
    +
      assert (E3 : len = 3) by lia.
      zs. zs. zs. zs. zs.
      apply evt_done. unfold w3_postA. do 10 eexists.
      split; [eapply FFLA_intro; cbn [f_hold f_in f_out f_bits]; unfold ff_spA; Zg_inffast_defs.ffreg|].
      split; [exact MU|]. split; [exact WM|]. split; [assumption|].
      split; [unfold FRMC, ffc_cells, ff_frame_cellsA, ff_spA; exact FRM|].
      subst outF. rewrite EobF3, E3. change (Z.to_nat (3 - 3)) with 0%nat. cbn [cblit].
      replace (out + 3) with (out + 1 + 1 + 1) by lia.
      split; [exact OUT| exact OBT3].
Qed.

Local Ltac w3_fin MU WM FRM OUT HOBT :=
  apply evt_done; unfold w3_postA; do 10 eexists;
  split; [eapply FFLA_intro; cbn [f_hold f_in f_out f_bits]; unfold ff_spA; Zg_inffast_defs.ffreg|];
  split; [exact MU|]; split; [exact WM|]; split; [assumption|];
  split; [unfold FRMC, ffc_cells, ff_frame_cellsA, ff_spA; exact FRM|];
  split; [exact OUT| exact HOBT].

Lemma ffA_w3L : forall fr ob out len hold bits fin obF outF sv0 (x10 x11 x13 x15 x16 x17 x21 x29 : word) (me m : mem),
  CPSA X s -> IΣ RT X Σ -> ART RT Σ me -> iwin asegs me (ix_L X) s -> munch (ffWl X) me m -> wmono asegs me m ->
  FRMC X s c r sv sv0 m -> OUTA X c ob out m -> mem_inv asegs m ->
  0 <= out -> out + len <= Z.of_nat (length (ix_rest0 X)) -> 3 <= len -> arr_len ob = Z.of_nat (length (ix_rest0 X)) ->
  OBT ob out -> srcn s out fr len ->
  0 <= hold < 2^64 -> 0 <= bits < 2^64 -> 0 <= fin <= arr_len (ix_input X) ->
  obF = cblit (is_window s) fr ob out (Z.to_nat len) -> outF = out + len ->
  evt asegs (w3_postA X s c r sv F fc hold bits fin obF outF me)
    (FFCA X s c r F fc fin hold bits PA_FF_W3 (wz (il_S (ix_L X) + 8)) (wz (ffromA X fr)) (wz (il_NO (ix_L X) + out)) (wz len) x10 x11 x13 x15 x16 x17
          (wz (Z.shiftr (il_S (ix_L X)) 3 + SHB)) x21 (wz (il_S (ix_L X) + 32)) x29 (wz (Z.shiftr (il_S (ix_L X) + 8) 3 + SHB)) m).
Proof.
  intros fr ob out len hold bits fin obF outF sv0 x10 x11 x13 x15 x16 x17 x21 x29 me m HS HSg HA Gwin MU WM FRM OUT MI Ho Hol H3 Lob HOBT SR Rh Rb Rfin EobF EoutF.
  w3_open HS HSg XO. unfold FFCA, PA_FF_W3. unfold ff_spA in *.
  zs.
  eapply evt_eq; [| eapply (ffA_w3l (Z.to_nat len) fr out 0 fr ob out len);
    first [exact HS | exact HSg | exact HA | exact Gwin | exact MU | exact WM | exact FRM | exact OUT | exact EobF | exact HOBT | exact SR | assumption | lia] ].
  eapply FFCA_intro; ffregA.
Qed.

Lemma ffA_w3s : forall fr ob out len hold bits fin obF outF sv0 (x10 x11 x13 x15 x16 x17 x21 x29 : word) (me m : mem),
  CPSA X s -> IΣ RT X Σ -> ART RT Σ me -> iwin asegs me (ix_L X) s -> munch (ffWl X) me m -> wmono asegs me m ->
  FRMC X s c r sv sv0 m -> OUTA X c ob out m -> mem_inv asegs m ->
  0 <= out -> out + len <= Z.of_nat (length (ix_rest0 X)) -> 0 <= len <= 2 -> arr_len ob = Z.of_nat (length (ix_rest0 X)) ->
  OBT ob out -> srcn s out fr len ->
  0 <= hold < 2^64 -> 0 <= bits < 2^64 -> 0 <= fin <= arr_len (ix_input X) ->
  obF = cblit (is_window s) fr ob out (Z.to_nat len) -> outF = out + len ->
  evt asegs (w3_postA X s c r sv F fc hold bits fin obF outF me)
    (FFCA X s c r F fc fin hold bits 0xa6c5c (wz (il_S (ix_L X) + 8)) (wz (ffromA X fr)) (wz (il_NO (ix_L X) + out)) (wz len) x10 x11 x13 x15 x16 x17
          (wz (Z.shiftr (il_S (ix_L X)) 3 + SHB)) x21 (wz (il_S (ix_L X) + 32)) x29 (wz (Z.shiftr (il_S (ix_L X) + 8) 3 + SHB)) m).
Proof.
  intros fr ob out len hold bits fin obF outF sv0 x10 x11 x13 x15 x16 x17 x21 x29 me m HS HSg HA Gwin MU WM FRM OUT MI Ho Hol Hlen Lob HOBT SR Rh Rb Rfin EobF EoutF.
  w3_open HS HSg XO. unfold FFCA, FRMC, ffc_cells, ff_frame_cellsA, OUTA in *. unfold ff_spA in *.
  unfold ffWl, ff_spA in MU.
  zs. br_cases K.
  -
    assert (E0 : len = 0) by lia. subst len outF obF.
    zs. zs. zs. zs. zs.
    change (Z.to_nat 0) with 0%nat. cbn [cblit]. rewrite Z.add_0_r.
    w3_fin MU WM FRM OUT HOBT.
  -
    eapply evt_eq; [| eapply (ffA_w3t fr ob out len);
      first [exact HS | exact HSg | exact HA | exact Gwin | exact MU | exact WM | exact FRM | exact OUT | exact EobF | exact HOBT | exact SR | assumption | lia] ].
    eapply FFCA_intro; ffregA.
Qed.
End W3.

End RTS2.
