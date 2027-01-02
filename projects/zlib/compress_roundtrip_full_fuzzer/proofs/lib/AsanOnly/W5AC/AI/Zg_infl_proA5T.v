(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** The inflate prologue with the transfer: [ipro_cpsT] is [ipro_cps] whose post also says that every model invariant of
    the entry state holds at the post state (the fake-frame push carries it).  Proof: [ipro_cps] at the transfer-ghost
    signature [RTT RT Σ], whose ART at the post state is RT's ART together with the transfer.  NEW, beside the original,
    which is unchanged. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.NodesA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.SysStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Zg_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeS2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflate_runA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeH.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_iimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_proA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_proA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_proA3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_proA4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_proA0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.RT_ifaceVF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_proA5.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_rtT.

Section IPRO5T.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis SM0 :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_ifaceVF.stack_malloc_contractVF RT 0.
Variables (Σ : rts RT) (PMc : Model -> Prop).
Variables (ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem).
Variables (usp lo flush sf : Z) (sk : nat) (L : ilay) (s : inflate_state) (zc : ZCall) (rest0 : list byte) (hasw : bool).
Variable wb : Z.

Local Notation ipX := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_proA5.ipX RT Σ
  ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m usp lo flush sf sk L zc rest0 hasw wb).
Local Notation FRF := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_proA5.FRF lo L
  s hasw).
Hypothesis FDO : vmgrow_stable PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis HA0 : ART RT Σ m.
Hypothesis MI0 : mem_inv asegs m.
Hypothesis STK0 : stk asegs m lo usp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis LOU : lo + 0x10300 <= usp.
Hypothesis USPH : usp + 16 <= 2^47.
Hypothesis USP16 : usp mod 16 = 0.
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis USP0 : usp <= rt_sp0 RT Σ.
Hypothesis FRMAX : (length (rt_frames RT Σ) + 8 <= FRAMES_MAX)%nat.
Hypothesis LAY : ilay_okA haII L s.
Hypothesis ZS0 : izs haII asegs m L (icall_of_zcall zc).
Hypothesis ST0 : IST haII asegs m L s.
Hypothesis ZSH0 : zsh asegs m (il_S L) 14.
Hypothesis IN0 : u8ro asegs m (il_NI L) (av8 (arr_of_list (zc_input zc)) (arr_len (arr_of_list (zc_input zc)))).
Hypothesis OUT0 : u8arr asegs m (il_NO L) (iout_bytes rest0 (icall_of_zcall zc) 0).
Hypothesis INAs : In (il_As L, ZI_SIZE) (rt_live RT Σ).
Hypothesis INsf : In (sf, sk) (rt_frames RT Σ).
Hypothesis SF1 : sf <= il_S L.
Hypothesis SF2 : il_S L + 112 <= sf + fs_size sk - 8.
Hypothesis INAw : hasw = true -> In (il_Aw L, 2 ^ is_wbits s) (rt_live RT Σ).
Hypothesis HWN : is_window_blk s <> None -> hasw = true.
Hypothesis HWBL : is_window_blk s <> None -> wb = is_wbits s.
Hypothesis MR : HEAD <= is_mode s <= SYNC.
Hypothesis BR : 0 <= is_bits s < 64.
Hypothesis HR : 0 <= is_hold s < 2^64.
Hypothesis RAI : 0 <= zlength (zc_input zc) < 2^31.
Hypothesis RAO : 0 <= zc_avail_out zc < 2^31.
Hypothesis RR0 : Z.of_nat (length rest0) = zc_avail_out zc.
Hypothesis RF : 0 <= flush <= 6.
Hypothesis XOK : forall spb Fr, (spb = usp - 640 \/ spb = usp - 656) -> spb mod 32 = 0 -> FRF Fr -> ix_ok (ipX spb Fr).

Local Ltac ghost_ex H :=
  lazymatch type of H with
  | ex _ => let x := fresh "x" in destruct H as [x H]; ghost_ex H
  | _ => idtac
  end.

Lemma ipro_cpsT : forall t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra (wz usp) gp (wz TP_A) t0 t1 t2 s0 s1 (wz (il_S L)) (wz flush) a2 a3 a4 a5 a6 a7
                                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_INFLATE m)))
    (fun cf => exists Σ1 spb Fr, (forall mo, ARTM RT Σ mo -> ARTM RT Σ1 mo)
        /\ ASTA RT Σ1 PMc (IHEAD RT (ipX spb Fr) (W0 s zc) Σ1) cf
        /\ ix_ok (ipX spb Fr) /\ IΣ RT (ipX spb Fr) Σ1
        /\ rt_frames RT Σ1 = (Fr, 0%nat) :: rt_frames RT Σ /\ rt_live RT Σ1 = rt_live RT Σ /\ rt_sp0 RT Σ1 = rt_sp0 RT Σ /\ rt_vsh RT Σ1 = rt_vsh RT Σ
        /\ rt_credit RT Σ1 = rt_credit RT Σ).
Proof.
  intros t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 T cf Hcf Hk.
  apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_proA5.ipro_cps (RTT RT Σ)
    (art_facts_T RT Σ AF) (smVF_T RT Σ 0 SM0) Σ PMc ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
           F fc m usp lo flush sf sk L s zc rest0 hasw wb FDO MST (ART_T_refl RT Σ m HA0) MI0 STK0 LOS LOU USPH USP16 LOW FRMAX LAY
           ZS0 ST0 ZSH0 IN0 OUT0 INAs INsf SF1 SF2 INAw HWN HWBL MR BR HR RAI RAO RF XOK t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 T cf Hcf).
  intros c (Σ1 & spb & Fr & Hc1 & XO & HS & FRS1 & LV1 & SP1 & VS1 & CR1).
  destruct (ASTA_unpack (RTT RT Σ) Σ1 _ _ c Hc1) as (ms1 & HH & Hc1'). clear Hc1.
  unfold IHEAD in HH. ghost_ex HH. destruct HH as (E1 & HM & HA1 & TR).
  apply Hk. exists Σ1, spb, Fr. split; [exact TR|].
  split; [| exact (conj XO (conj HS (conj FRS1 (conj LV1 (conj SP1 (conj VS1 CR1))))))].
  eapply ASTA_conseq; [exact Hc1'|]. intros ms <-. subst ms1.
  unfold IHEAD. do 15 eexists. split; [reflexivity| split; [exact HM| exact HA1]].
Qed.
End IPRO5T.
