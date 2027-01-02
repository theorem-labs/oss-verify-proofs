(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* unit-d            (AMEND-6 re-cut, g-residue       ): REPLACE of ZL2W/RtInflJA.v md5                                  (       ) by                         proves F4's RtInflJS r1 at ichg := e3 AMEND-6's window term (the model's ask), with icost the need alone.  Edits marked [A6]. *)
(** * ZL2W.RtInflJA — INFJ: inflate(strm, fl) at J on the round-trip ASan image, at the AX rep (g-residue,           ;
      item (b) text 3, piece (d)).  NEW.
    [inflate_JMA]: RtInflJS.inflate_JMstmtA at isr := RtIRepAX.isrA, isown := RtIRepAX.isownA, from             's
    generated machine half ZL2W/RtInflJG (inflate_JgA_ask / inflate_JgA_noask: e3 at the harness words, both arms) and
    route (A)'s model step (M0J/IStepE.istep), as the plain row's M0J/IBrRT2 does at W5N:
    - the model's ask is the machine's window want (IStepE.ask_agree; IWb15.ask_n_wbits for its size);
    - the model's answer ic_at is W5's zi_inflatePA at the same call (IStepE.istep), and the new rep is isrA's;
    - the model facts of one call are IBrRT's [zfacts] (a Section hypothesis, as in IBrRT2).
    Named Section hypotheses: RtInflJG's (AF MR_mat MR_clV MALLCch SM0 MALLOCV MCPY ADLER32 LOOPF), ZFACTS, and the
    cost table's ICOST_OK (the call's window and e2's cost fit [icost]). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Permutation.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJAProofs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.MallocCoreJch.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtDinitJ.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.Bytes ubsan_halts.Lib.Arr ubsan_halts.Lib.Mem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.ZApi ubsan_halts.Spec.ZHarness ubsan_halts.Spec.ZInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.InflateArms ubsan_halts.Z.Inflate ubsan_halts.Z.HarnessSmall
  ubsan_halts.Z.ZApiInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_unwind_chain.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceV
  AsanOnly.W5A.A.RT_ifaceVI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceVF. (* [A6] *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.RetF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zg_infl_iface_flA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_loopLA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5AC.AI.Z_zriA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.Zc_zrdA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zr_infl_rg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA AsanOnly.ZL2W.RtInflJG
  AsanOnly.ZL2W.RtInflJS AsanOnly.ZL2W.RtIRepAX AsanOnly.ZL2W.RtDeflKitA2 Core.ZL2W.RtM2Defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtJMcpsP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.Tr Core.M0J.TrLeave
  Core.M0J.TrCall Core.M0J.IStepE Core.M0J.IStepK Core.M0J.IWb15.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.IBrRT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Malloc.Malloc_ifaceP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZG.RefInflateEqU
  ubsan_halts.ZG.RefInflateEqD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Z_infl_defs_tac.
#[local] Existing Instance harness_allocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Z_infl_defs_tac.slia_W5N_P_Z_infl_defs. (* slia
  pin (        applier): winner W5N/P/Z_infl_defs.v *)
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).
#[local] Transparent the_zapi.

(** W5AR's rep record (W5A's deflate half, unused here) *)
Definition RIA : zrepsA := mkZrepsA Zc_zrdA.zr_dCA
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_zriA.zr_iA Zc_zrdA.zr_dCA_frame
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_zriA.zr_iA_frame Zc_zrdA.zr_dCA_stream
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_zriA.zr_iA_stream.

(** W5A's region form is W5N's, word for word *)
Lemma zi_inflatePA_P : forall fl inp x aout ok, zi_inflatePA fl inp x aout ok =
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_infl_rg.zi_inflateP fl inp x aout ok.
Proof. reflexivity. Qed.
Lemma zi_wantsPA_P : forall fl inp x aout, zi_wantsPA fl inp x aout =
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_infl_rg.zi_wantsP fl inp x aout.
Proof. reflexivity. Qed.

(** IBrRT2's [C] lemma: 1 << w as the spec model computes it is 2 ^ w at the window bits SRNGq allows *)
Lemma mul32_shl_powA : forall w, w = 0 \/ 8 <= w <= 23 -> ubsan_halts.ZlibSpec.zmodel.ZIface.mul32
  (ubsan_halts.ZlibSpec.zmodel.ZIface.shl32 1 w) 1 = 2 ^ w.
Proof.
  intros w H. assert (R : 0 <= w <= 23) by lia.
  assert (B : 0 <= 2 ^ w < 2 ^ 32) by (split; [apply Z.pow_nonneg; lia| apply Z.pow_lt_mono_r; lia]).
  unfold ubsan_halts.ZlibSpec.zmodel.ZIface.mul32, ubsan_halts.ZlibSpec.zmodel.ZIface.shl32,
    ubsan_halts.ZlibSpec.zmodel.ZIface.wrap32. change 4294967295 with (Z.ones 32).
  rewrite Z.shiftl_1_l by lia. rewrite !Z.land_ones by lia. rewrite Z.mul_1_r.
  repeat rewrite (Z.mod_small (2 ^ w) (2 ^ 32)) by exact B. reflexivity.
Qed.

(** a footprint's order does not matter to [outside] *)
Lemma outside_perm : forall (W W' : list (Z * Z)) x, Permutation W W' -> outside W x -> outside W' x.
Proof.
  intros W W' x HP. induction HP as [| [l h] W W' HP IH | [l1 h1] [l2 h2] W | W W' W'' HP1 IH1 HP2 IH2];
    cbn [outside]; intros H.
  - exact I.
  - destruct H as (H1 & H2). exact (conj H1 (IH H2)).
  - destruct H as (H1 & H2 & H3). exact (conj H2 (conj H1 H3)).
  - exact (IH2 (IH1 H)).
Qed.

Lemma mcost_nonneg_a : forall n, 0 <= mcost n.
Proof. intros n. unfold mcost. destruct (n <=? 64512) eqn:E; [lia| apply Z.leb_gt in E; lia]. Qed.

Section InflJA.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.AsanRes}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.
Hypothesis MR_P : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtJMcpsP.mr_pcl vmgrow_stable
  MR RT.
Hypothesis MALLCch : malloc_coreJch step nexit silent MR RT
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Prog.ps_so
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.a_malloc_k.
Hypothesis SM0 : stack_malloc_contractVF RT 0. (* [A6] the F contract, as RtInflJG r2u and the AMEND-6 tops *)
Hypothesis MALLOCV : malloc_contractV_gen RT.
Hypothesis MCPY : memcpy_icontractV RT e_asan_memcpy.
Hypothesis ADLER32 : adler32_specA.
Hypothesis LOOPF : forall fl, 0 <= fl <= 6 -> loopL_okA RT fl.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation zA := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.rzc_specA cu u2win).
(** the plain row's model facts of one call (IBrRT.zfacts, its Section hypothesis there too) *)
Hypothesis ZFACTS : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.IBrRT.zfacts.
(** the cost: the call's window and e2's cost fit [icost] (the cost table's) *)
Variable icost : Z -> Z -> Z.
Hypothesis ICOST_OK : forall (i : IRealS.istate
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr) x s_z inp room fl, IREL2 i x s_z ->
  mcost (i_wszPA fl inp x room) <= icost (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtLoop.rlen
    inp) room. (* [A6] *)
(** [A6] the call's charge at AX: e3 AMEND-6's window term, read off the model's own ask *)
Definition ichgA (i : IRealS.istate OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr) (inp
  : list Z) (room fl : Z) (_ : Z * IRealS.istate
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr * Z * list Z) : Z :=
  match OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.iask i inp room fl with Some n =>
    mcost n | None => 0 end.

Theorem inflate_JMA : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtInflJS.inflate_JMstmtA
  step nexit silent MR RT cu u2win OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIRepAX.isrA
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIRepAX.isownA icost ichgA. (* [A6] *)
Proof.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtInflJS.inflate_JMstmtA.
  intros fl Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m S P Q
    room base i inp p1 p2 lo s.
  intros RFL H0 H1 H2 FC PUB ISR LVP SOK ENV UW BYT BYTF INP WR Q0 INQ SEP RIN RRM LVM CR.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIRepAX.isrA_facts i m S ISR) as
    (WBR & WLEN).
  pose proof ISR as (x & s_z & ZR & HR2 & HWz).
  pose proof HR2 as (IRz & ATz & ETR & EZS & SINVi & ZRNG).
  (* the totals at entry (IBrRT2's ETI / ETO / RTI / RTO) *)
  assert (ETI : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMProg.zc_itin zA i = i_total_in za
    x).
  { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.rzc_specA. cbn
    [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMProg.zc_itin]. unfold IRealS.i_tin. rewrite <-
    EZS. unfold the_zapi.
    cbn [i_total_in ubsan_halts.Z.ZApiInst.zinst trZS ubsan_halts.ZlibSpec.zmodel.ZIface.zs_total_in]. reflexivity. }
  assert (ETO : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMProg.zc_itout zA i = i_total_out za
    x).
  { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.rzc_specA. cbn
    [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMProg.zc_itout]. unfold IRealS.i_tout. rewrite
    <- EZS. unfold the_zapi.
    cbn [i_total_out ubsan_halts.Z.ZApiInst.zinst trZS ubsan_halts.ZlibSpec.zmodel.ZIface.zs_total_out]. reflexivity. }
  assert (RTI : 0 <= i_total_in za x < 2 ^ 64).
  { rewrite <- ETI. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.rzc_specA. cbn
    [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMProg.zc_itin]. unfold IRealS.i_tin. destruct
    ZRNG as (R1 & _). exact R1. }
  assert (RTO : 0 <= i_total_out za x < 2 ^ 64).
  { rewrite <- ETO. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.rzc_specA. cbn
    [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMProg.zc_itout]. unfold IRealS.i_tout. destruct
    ZRNG as (_ & R2 & _). exact R2. }
  (* the window's size, in both models (IBrRT2's EWS) *)
  assert (EWS : i_wszA x = 2 ^ ubsan_halts.ZlibSpec.zmodel.InflateState.is_wbits (IRealS.ii_x i)).
  { unfold i_wszA. rewrite <- ETR. cbn [trIS ubsan_halts.ZlibSpec.zmodel.InflateState.is_wbits].
    pose proof IRz as IR0. unfold ubsan_halts.ZG.ZTaintI.IREL,
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.ZG.RefInflateEqU.ICALL,
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.ZG.RefInflateEqD.IEQ in IR0. cbv zeta in IR0.
    destruct IR0 as (((_ & _ & _ & _ & _ & _ & _ & _ & WB0 & _) & _) & _). f_equal. first [exact WB0 | symmetry; exact WB0]. }
  (* the room's present bytes *)
  destruct (RtDeflKitA2.wr_at_bytesA m Q room ltac:(lia) WR) as (obs & LOB & BQ).
  set (old := map (fun b : byte => bv_unsigned b) obs).
  assert (TOB : to_bytes old = obs).
  { unfold old, to_bytes. rewrite map_map. rewrite <- (map_id obs) at 2. apply map_ext. intros b.
    apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range. }
  assert (LOLD : zlength old = room) by (unfold old, zlength; rewrite length_map; exact LOB).
  (* the stream's chunks, up to order *)
  assert (PCH : Permutation (map (RtEnvAX.oblk
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIRepAX.isownA i))
                  (i_chunksN (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIRepAX.iw_optA i)
                    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr (IRealS.ii_s i))
                    (i_wszA x))).
  { rewrite EWS. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIRepAX.chA_perm i
    WLEN). }
  (* RtInflJG's pre *)
  assert (PRE : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtInflJG.inflG_pre RT RIA fl Σ ra
    sp gp tp s0 a0 a1 m S P Q (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr
    (IRealS.ii_s i)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIRepAX.iw_optA i) base
    inp old
                  x room p1 p2 lo).
  { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtInflJG.inflG_pre.
    split; [exact RFL|]. split; [exact H0|]. split; [exact H1|]. split; [exact H2|].
    split; [rewrite <- ETI, <- ETO; exact PUB|].
    split; [unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIRepAX.chA in ZR; rewrite <-
      EWS in ZR; exact ZR|].
    split; [eapply Permutation_trans; [exact LVP| apply Permutation_app_tail; exact PCH]|].
    split; [exact SOK|]. split; [exact ENV|]. split; [exact UW|].
    split; [exact BYT|]. split; [exact BYTF|].
    split; [destruct INP as [(EP & EI)|(PP & IC)]; [left; subst inp; split; [exact EP| reflexivity]| right; split; [exact PP| exact IC]]|].
    split; [rewrite TOB; exact BQ|]. split; [exact LOLD|]. split; [exact Q0|]. split; [exact INQ|].
    split; [exact SEP|].
    split; [exact RTI|]. split; [exact RIN|]. split; [exact RRM|]. split; [exact RTO|].
    split; [exact LVM|].
    pose proof (ICOST_OK i x s_z inp room fl HR2) as IC. lia. }
  (* route (A)'s call facts (IBrRT2's HOK / HC / HZC) *)
  assert (HOK : IRealS.izc_ok inp room = true).
  { unfold IRealS.izc_ok. unfold RtLoop.rlen in RIN. apply andb_true_iff. split; [apply andb_true_iff; split|].
    - apply Z.ltb_lt. lia.
    - apply Z.leb_le. lia.
    - apply Z.ltb_lt. lia. }
  assert (HC : IRealS.izc i inp room = trZC (ubsan_halts.Z.ZApiInst.zi_zcall
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_infl_rg.pad_in x inp) x
    (ubsan_halts.Z.ZIface.zlength inp) room)).
  { rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_infl_rg.zcallP_fl inp x room (proj1
    RTI)). unfold IRealS.izc, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_infl_rg.zi_zcallP,
    trZC.
    cbn [ubsan_halts.Z.ZIface.zc_input ubsan_halts.Z.ZIface.zc_avail_out ubsan_halts.Z.ZIface.zc_strm].
    rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.IBrRT.bytes_mod_id inp BYTF), EZS.
      reflexivity. }
  assert (HZC : ubsan_halts.Z.RefInflateEqS.ZC (ubsan_halts.Z.ZApiInst.zi_zcall
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_infl_rg.pad_in x inp) x
    (ubsan_halts.Z.ZIface.zlength inp) room)).
  { rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_infl_rg.zcallP_fl inp x room (proj1
    RTI)). unfold ubsan_halts.Z.RefInflateEqS.ZC,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_infl_rg.zi_zcallP. cbn
    [ubsan_halts.Z.ZIface.zc_input ubsan_halts.Z.ZIface.zc_avail_out].
    unfold ubsan_halts.Z.ZIface.zlength, RtLoop.rlen in *. split; [lia|]. split; [lia| exact BYTF]. }
  (* the size the call asks for is the window RtInflJG grants (IBrRT2's ASZ, at i_wszPA) *)
  assert (ASZ : forall n, snd (ubsan_halts.ZlibSpec.zmodel.HarnessFacts.inflate_p
    ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref None (IRealS.ii_x i) (IRealS.izc i inp room) fl) = Some n ->
                n = i_wszPA fl inp x room).
  { intros n EA.
    pose proof (call_cpre i x s_z inp room
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_infl_rg.pad_in x inp)
      (ubsan_halts.Z.ZIface.zlength inp) room HR2 HOK HC HZC) as CP.
    pose proof (tr_inflate_p (ubsan_halts.ZG.ZTaintI.wans_g (fun _ => 0) true) s_z (ubsan_halts.Z.ZApiInst.zi_zcall
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_infl_rg.pad_in x inp) x
      (ubsan_halts.Z.ZIface.zlength inp) room) fl CP)
      as (_ & TR).
    assert (NN : ubsan_halts.ZG.ZTaintI.wans_g (fun _ => 0) true <> None) by (unfold ubsan_halts.ZG.ZTaintI.wans_g;
      discriminate).
    specialize (TR (or_introl NN)).
    pose proof (ask_n_wbits (ubsan_halts.ZG.ZTaintI.wans_g (fun _ => 0) true) (IRealS.ii_x i) (IRealS.izc i inp room) fl
      n EA) as N1.
    rewrite <- ETR, HC in N1. rewrite TR in N1. cbn [fst trIS ubsan_halts.ZlibSpec.zmodel.InflateState.is_wbits] in N1.
    pose proof HR2 as (HIR & HT & _ & _ & HSI & HG).
    destruct (izc_facts i inp room HOK HG) as [ZC N4].
    rewrite <- ETR in HSI. rewrite HC in ZC, N4.
    pose proof (spec_post (ubsan_halts.ZG.ZTaintI.wans_g (fun _ => 0) true) (trIS s_z) (trZC
      (ubsan_halts.Z.ZApiInst.zi_zcall
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_infl_rg.pad_in x inp) x
      (ubsan_halts.Z.ZIface.zlength inp) room))
                  fl HSI ZC N4) as [[[[SR _] _] _] _].
    rewrite TR in SR. cbn [fst] in SR. destruct SR as (_ & _ & _ & _ & _ & _ & _ & _ & WRB & _). cbn [trIS
      ubsan_halts.ZlibSpec.zmodel.InflateState.is_wbits] in WRB.
    destruct (P.Zr_infl_fl.zi_stepG_fl fl s_z x
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_infl_rg.pad_in x inp)
      (ubsan_halts.Z.ZIface.zlength inp) room (fun _ => 0) true HIR HT HZC)
      as (s_c' & EZ & IR1 & _).
    cbv zeta in EZ, IR1.
    unfold i_wszPA. rewrite zi_inflatePA_P,
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_infl_rg.zi_inflateP_fl fl inp x room true
      (proj1 RTI)), EZ. cbn [fst].
    unfold i_wszA. cbn [ubsan_halts.Z.ZApiInst.iz_s].
    unfold ubsan_halts.ZG.ZTaintI.IREL,
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.ZG.RefInflateEqU.ICALL,
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.ZG.RefInflateEqD.IEQ in IR1. cbv zeta in IR1.
    destruct IR1 as (((_ & _ & _ & _ & _ & _ & _ & _ & WB1 & _) & _) & _). cbn [ubsan_halts.Z.ZApiInst.iz_s] in WB1.
    first [rewrite <- WB1 | rewrite WB1]. rewrite N1. apply mul32_shl_powA. exact WRB. }
  assert (ASK : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.iask i inp room fl
                = if i_wantsPA_fl fl inp x room
                  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIRepAX.iw_optA i) then Some
                  (i_wszPA fl inp x room) else None).
  { rewrite iask_eq. unfold iaskL. rewrite HOK. unfold i_wantsPA_fl,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIRepAX.iw_optA.
    destruct (IRealS.ii_w i) as [pw|] eqn:EW; cbn [negb option_map].
    - rewrite andb_false_r. reflexivity.
    - rewrite andb_true_r. rewrite zi_wantsPA_P,
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_infl_rg.zi_wantsP_fl fl inp x room (proj1
      RTI)).
      pose proof (ask_agree i x s_z inp room fl
        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_infl_rg.pad_in x inp)
        (ubsan_halts.Z.ZIface.zlength inp) room HR2 HOK HC HZC (fun _ => 0)) as (AG & _).
      destruct (snd (ubsan_halts.ZlibSpec.zmodel.HarnessFacts.inflate_p
        ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref None (IRealS.ii_x i) (IRealS.izc i inp room) fl)) as [n|]
        eqn:EA.
      + rewrite (ASZ n eq_refl). rewrite (proj1 AG ltac:(discriminate)). reflexivity.
      + destruct (P.Zr_infl_fl.zi_wantsG_fl fl
        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_infl_rg.pad_in x inp) x
        (ubsan_halts.Z.ZIface.zlength inp) room) eqn:EWW; [|reflexivity].
        exfalso. exact ((proj2 AG eq_refl) eq_refl). }
  (* the post, from RtInflJG's at the same model result (route (A)'s step; IBrRT2's POSTOK) *)
  assert (POSTOK : forall (a : option (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr *
    list Z)) (w' : option Z) s' Σ' ms',
    (i_wantsPA_fl fl inp x room (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIRepAX.iw_optA
      i) = true ->
       exists g0 wj0, a = Some (g0, wj0) /\ w' = Some
         (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr g0)) ->
    (i_wantsPA_fl fl inp x room (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIRepAX.iw_optA
      i) = false -> a = None /\ w' =
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIRepAX.iw_optA i) ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtInflJG.inflG_post RT RIA fl Σ ra sp gp tp
      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m S P Q
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr (IRealS.ii_s i))
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIRepAX.iw_optA i) base inp old x room s
        w' s' Σ' ms' ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtInflJS.inflJ_post RT cu u2win
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIRepAX.isrA
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIRepAX.isownA ichgA Σ ra sp gp tp s0 s1
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m S P Q
      room fl base i inp (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.ic_at i inp room a
        fl) s' Σ' ms'). (* [A6] *)
  { intros a w' s' Σ' ms' HAT HAF POST.
    pose proof ASK as ASK'. rewrite iask_eq in ASK'.
    assert (HAgr : IRealS.ii_w i = None -> snd (ubsan_halts.ZlibSpec.zmodel.HarnessFacts.inflate_p
      ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref None (IRealS.ii_x i) (IRealS.izc i inp room) fl) <> None ->
                   exists pw jw, a = Some (pw, jw)).
    { intros EW NA.
      assert (EWT : i_wantsPA_fl fl inp x room
        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIRepAX.iw_optA i) = true).
      { unfold i_wantsPA_fl, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIRepAX.iw_optA.
        rewrite EW. cbn [option_map]. rewrite andb_true_r.
        rewrite zi_wantsPA_P,
          (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_infl_rg.zi_wantsP_fl fl inp x room
          (proj1 RTI)).
        pose proof (ask_agree i x s_z inp room fl
          (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_infl_rg.pad_in x inp)
          (ubsan_halts.Z.ZIface.zlength inp) room HR2 HOK HC HZC (fun _ => 0))
          as (AG & _).
        exact (proj1 AG NA). }
      destruct (HAT EWT) as (g0 & wj0 & -> & _). exists g0, wj0. reflexivity. }
    assert (HAz : IRealS.ii_w i = None -> iaskL i inp room fl <> None -> a <> None).
    { intros EW NA. unfold iaskL in NA. rewrite HOK, EW in NA. cbn [negb] in NA.
      destruct (HAgr EW NA) as (pw & jw & ->). discriminate. }
    pose proof (istep i x s_z inp room fl
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_infl_rg.pad_in x inp)
      (ubsan_halts.Z.ZIface.zlength inp) room HR2 HOK HC HZC a HWz HAgr) as IST.
    pose proof (ZFACTS i inp room a fl x s_z HR2
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIRepAX.isrA_head i m S ISR) HOK HAz) as
      ZF.
    cbv zeta in IST.
    destruct (zstepL i inp room a fl) as [[[[i1 used] outb] rc] msg] eqn:EZL.
    destruct (P.Zr_infl_fl.zi_inflate_fl fl
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_infl_rg.pad_in x inp) x
      (ubsan_halts.Z.ZIface.zlength inp) room true) as [[[[x1 ai1] ao1] bs] rc1] eqn:EWF.
    destruct IST as (ERC & EOB & EUS & EAO & ESS & ESW & (s_z1 & HR21)).
    destruct ZF as (ZRC & ZOB & ZUS & ZOL & ZTO & ZTI).
    assert (EIC : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.ic_at i inp room a fl = (rc,
      i1, used, outb)).
    { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.ic_at. rewrite (zstep_eq i inp
      room a fl), EZL. reflexivity. }
    rewrite EIC.
    (* RtInflJG's post at the same result *)
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtInflJG.inflG_post in POST.
    destruct POST as (ESO & p1' & p2' & ni' & POST).
    rewrite zi_inflatePA_P,
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_infl_rg.zi_inflateP_fl fl inp x room true
      (proj1 RTI)), EWF in POST.
    cbv beta iota in POST.
    destruct POST as ((m' & RSF & AFT & PRES & PUB' & ENI & ZR' & BQ') & LV' & FR' & SP' & VS' & CR').
    (* the stream's chunks after the call (IBrRT2's EWS1 / EBLK) *)
    assert (EWS1 : i_wszA x1 = 2 ^ ubsan_halts.ZlibSpec.zmodel.InflateState.is_wbits (IRealS.ii_x i1)).
    { pose proof HR21 as (IR21 & _ & ETR1 & _). unfold i_wszA. rewrite <- ETR1. cbn [trIS
      ubsan_halts.ZlibSpec.zmodel.InflateState.is_wbits].
      unfold ubsan_halts.ZG.ZTaintI.IREL,
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.ZG.RefInflateEqU.ICALL,
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.ZG.RefInflateEqD.IEQ in IR21. cbv zeta in
        IR21.
      destruct IR21 as (((_ & _ & _ & _ & _ & _ & _ & _ & WB2 & _) & _) & _). f_equal. first [exact WB2 | symmetry; exact WB2]. }
    assert (EBLK : i_chunksN w' (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr
      (IRealS.ii_s i)) (i_wszA x1) = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIRepAX.chA
      i1).
    { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIRepAX.chA,
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIRepAX.iw_optA. rewrite ESS, EWS1, ESW.
      destruct (i_wantsPA_fl fl inp x room
        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIRepAX.iw_optA i)) eqn:EWW.
      - destruct (HAT eq_refl) as (g0 & wj0 & -> & ->).
        destruct (IRealS.ii_w i) as [pw|] eqn:EW.
        + exfalso. unfold i_wantsPA_fl,
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIRepAX.iw_optA in EWW. rewrite EW in
          EWW. cbn [option_map] in EWW.
          rewrite andb_false_r in EWW. discriminate EWW.
        + rewrite ASK'. reflexivity.
      - destruct (HAF eq_refl) as (-> & ->). unfold
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIRepAX.iw_optA.
        destruct (IRealS.ii_w i) as [pw|] eqn:EW; [reflexivity|]. rewrite ASK'. reflexivity. }
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIRepAX.isrA_of_rep i1 x1 s_z1
      m' S ltac:(rewrite <- EBLK; exact ZR') HR21) as ISR1.
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIRepAX.isrA_facts i1 m' S ISR1)
      as (_ & WLEN1).
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIRepAX.chA_perm i1 WLEN1) as
      PCH1.
    assert (EIN : ubsan_halts.Z.ZIface.zlength (ubsan_halts.Z.ZIface.zc_input (ubsan_halts.Z.ZApiInst.zi_zcall
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_infl_rg.pad_in x inp) x
      (ubsan_halts.Z.ZIface.zlength inp) room)) = RtLoop.rlen inp).
    { rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_infl_rg.zcallP_fl inp x room
      (proj1 RTI)). reflexivity. }
    rewrite EIN in EUS. subst outb.
    assert (E1 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMProg.zc_itin zA i1 = i_total_in za
      x1).
    { pose proof HR21 as (_ & _ & _ & EZS1 & _).
      unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.rzc_specA. cbn
        [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMProg.zc_itin]. unfold IRealS.i_tin.
        rewrite <- EZS1. unfold the_zapi.
      cbn [i_total_in ubsan_halts.Z.ZApiInst.zinst trZS ubsan_halts.ZlibSpec.zmodel.ZIface.zs_total_in]. reflexivity. }
    assert (E2 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMProg.zc_itout zA i1 = i_total_out
      za x1).
    { pose proof HR21 as (_ & _ & _ & EZS1 & _).
      unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.rzc_specA. cbn
        [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMProg.zc_itout]. unfold IRealS.i_tout.
        rewrite <- EZS1. unfold the_zapi.
      cbn [i_total_out ubsan_halts.Z.ZApiInst.zinst trZS ubsan_halts.ZlibSpec.zmodel.ZIface.zs_total_out]. reflexivity.
        }
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtInflJS.inflJ_post. cbv beta iota
      zeta.
    split.
    { exists m'. split; [rewrite ERC; exact RSF|]. split; [exact AFT|].
      split.
      { intros av AC OUT. apply (PRES av AC). eapply outside_perm; [| exact OUT].
        unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtInflJS.oiv, ZS_SIZEOF.
        apply Permutation_app_head.
        exact (Permutation_map (fun c => (fst c, fst c + snd c)) PCH). }
      split; [exact ISR1|].
      split.
      { exists p1', p2'. rewrite E1, E2.
        replace (P + used) with ni' by (unfold ubsan_halts.Z.ZIface.zlength, RtLoop.rlen in *; lia).
        replace (RtLoop.rlen inp - used) with ai1 by (unfold RtLoop.rlen in *; lia).
        replace (room - RtLoop.rlen bs) with ao1 by (unfold ubsan_halts.Z.ZIface.zlength, RtLoop.rlen in *; lia).
        exact PUB'. }
      split.
      { destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_zriA.zr_iA_stream m' S _
        x1 ZR') as (j64 & J64).
        assert (ALL : rw_cells asegs m' S (zs_pub ni' ai1 (i_total_in za x1) (Q + zlength bs) ao1 (i_total_out za x1) p1' p2'
                                            ++ [CB 64 j64])).
        { apply (proj2
          (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Malloc.Malloc_ifaceP.rw_cells_app asegs
          m' S _ _)). split; [exact PUB'| exact J64]. }
        destruct (rw_cells_forget asegs m' _ _ ALL) as (j & Hj). exists j. exact Hj. }
      { assert (LO : (length bs <= length old)%nat) by (unfold RtLoop.rlen, zlength in *; lia).
        rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.IBrRT.zstore0_appU bs old LO) in BQ'.
          unfold to_bytes in BQ'.
        rewrite map_app in BQ'.
        apply (proj1 (bytes_at_app _ m' Q _ _)) in BQ'. destruct BQ' as (OB & _). exact OB. } }
    split; [exact ZOB|].
    split; [eapply Permutation_trans; [exact LV'| rewrite EBLK; apply Permutation_app_tail; apply Permutation_sym; exact PCH1]|].
    split; [exact FR'|]. split; [exact SP'|]. split; [exact VS'|].
    split.
    { (* [A6] the charge is the window term: ASK ties the model's ask to the machine's want and size *)
      unfold ichgA. rewrite ASK. pose proof (mcost_nonneg_a (i_wszPA fl inp x room)) as MN.
      destruct (i_wantsPA_fl fl inp x room
        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIRepAX.iw_optA i)); unfold zlength,
        RtLoop.rlen in *; lia. }
    split; [exact ZRC|]. split; [exact ZUS|]. split; [exact ZOL|].
    split.
    { intros N1 N2 N3. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.rzc_specA. cbn
      [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMProg.zc_itin]. exact (ZTI N1 N2 N3). }
    { intros N1 N2 N3. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.rzc_specA. cbn
      [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMProg.zc_itout]. exact (ZTO N1 N2 N3). } }
  assert (EE : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtInflJS.INFL_ENTRY = e_inflate)
    by (vm_compute; reflexivity).
  rewrite EE.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.rzc_specA. cbn
    [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMProg.zc_icall]. rewrite ASK.
  destruct (i_wantsPA_fl fl inp x room
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIRepAX.iw_optA i)) eqn:EWANT.
  - eapply JM_mono.
    { exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtInflJG.inflate_JgA_ask step nexit
      silent MR RT AF MR_mat MR_P MALLCch SM0 MALLOCV MCPY ADLER32 LOOPF
               (fun q wj => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.ic_at i inp room
                 (Some (q, wj)) fl) [] RIA eq_refl fl Σ ra sp gp tp t0 t1 t2 s0 s1
               a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F (mkFc fc FC) m S P Q
                 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr (IRealS.ii_s i))
               (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIRepAX.iw_optA i) base inp old
                 x room p1 p2 lo s PRE EWANT). }
    intros r s' Σ' ms' (p & -> & POST).
    apply (POSTOK _ (Some p) s' Σ' ms'); [| intros E; discriminate E| exact POST].
    intros _. exists (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.bA p, p),
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.fit (i_wszPA fl inp x room) []).
      split; reflexivity.
  - eapply JM_mono.
    { exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtInflJG.inflate_JgA_noask step
      nexit silent MR RT AF MR_mat MR_P SM0 MCPY ADLER32 LOOPF
               (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.ic_at i inp room None fl) RIA
                 eq_refl fl Σ ra sp gp tp t0 t1 t2 s0 s1
               a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F (mkFc fc FC) m S P Q
                 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr (IRealS.ii_s i))
               (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIRepAX.iw_optA i) base inp old
                 x room p1 p2 lo s PRE EWANT). }
    intros r s' Σ' ms' (-> & POST).
    apply (POSTOK None (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIRepAX.iw_optA i) s' Σ'
      ms'); [intros E; discriminate E| intros _; split; reflexivity| exact POST].
Qed.
End InflJA.
