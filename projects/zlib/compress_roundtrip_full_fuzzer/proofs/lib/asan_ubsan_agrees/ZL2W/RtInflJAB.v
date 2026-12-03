(** * ZL2W.RtInflJAB — INFJ at B: inflate(strm, fl) at J on the round-trip ASan image at B, at the AX rep
      (       ,           ;           s1 (a)).  NEW.
    The B twin of               (md5                                 ):                      , exact edits with counts (module paths W5D ->
    W5E, W5A.A -> W5B.A (14), W5AR.AI -> W5BR.AI (4), RtDinitJ / RtImageA / RtInflJG / RtInflJS / RtIRepAX /
    RtEnvAX -> their B twins), plus a local copy of A's RtDeflKitA2.wr_at_bytesA over B's image (wr_at_bytesB).
    [inflate_JMA]: RtInflJSB.inflate_JMstmtA at isr := RtIRepBX.isrA, isown := RtIRepBX.isownA, from the machine
    half ZL2W/RtInflJGB (inflate_JgA_ask / inflate_JgA_noask) and route (A)'s model step, as at A. *)

Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.SliaPin.S_W5N_P_Z_infl_defs.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Permutation.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Prog.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Monad.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJAProofs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.MallocCoreJ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Ceiling.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtDinitJB.
Module SM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Monad.
Module PRG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Prog.
Module RMSp := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.
Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Module RMP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMProg.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr Mem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import Prelim ZApi ZHarness ZInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZProg ZIface InflateState InflateArms Inflate HarnessSmall ZApiInst.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_unwind_chain.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceVI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceVF. (* [A6] *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Fcsr0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RetF.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zg_infl_iface_flA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_loopLA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_zriA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zc_zrdA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zr_infl_rg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB RtInflJGB RtInflJSB RtIRepBX RtEnvB0 RtEnvBX RtM2Defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtJMcpsPB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtLoop.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.Tr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrLeave
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrCall OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.IStepE
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.IStepK OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.IWb15.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.IBrRT.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Malloc.Malloc_ifaceP.
Module ZRA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_zriA.
Module ZRG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zr_infl_rg.
Module JG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtInflJGB.
Module IJS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtInflJSB.
Module IRA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIRepBX.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZG.RefInflateEqU OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZG.RefInflateEqD.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.SliaPin.S_W5N_P_Z_infl_defs.slia_W5N_P_Z_infl_defs. (* slia pin (        applier): winner W5N/P/Z_infl_defs.v *)
Module ZEUb := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZG.RefInflateEqU.
Module ZEDb := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZG.RefInflateEqD.
Local Notation asegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).
#[local] Transparent the_zapi.

(** W5BR's rep record (W5B's deflate half, unused here) *)
Definition RIA : zrepsA := mkZrepsA Zc_zrdA.zr_dCA ZRA.zr_iA Zc_zrdA.zr_dCA_frame ZRA.zr_iA_frame Zc_zrdA.zr_dCA_stream
  ZRA.zr_iA_stream.

(** W5A's region form is W5N's, word for word *)
Lemma zi_inflatePA_P : forall fl inp x aout ok, zi_inflatePA fl inp x aout ok = ZRG.zi_inflateP fl inp x aout ok.
Proof. reflexivity. Qed.
Lemma zi_wantsPA_P : forall fl inp x aout, zi_wantsPA fl inp x aout = ZRG.zi_wantsP fl inp x aout.
Proof. reflexivity. Qed.

(** IBrRT2's [C] lemma: 1 << w as the spec model computes it is 2 ^ w at the window bits SRNGq allows *)
Lemma mul32_shl_powA : forall w, w = 0 \/ 8 <= w <= 23 -> SI.mul32 (SI.shl32 1 w) 1 = 2 ^ w.
Proof.
  intros w H. assert (R : 0 <= w <= 23) by lia.
  assert (B : 0 <= 2 ^ w < 2 ^ 32) by (split; [apply Z.pow_nonneg; lia| apply Z.pow_lt_mono_r; lia]).
  unfold SI.mul32, SI.shl32, SI.wrap32. change 4294967295 with (Z.ones 32).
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

(** B: A's RtDeflKitA2.wr_at_bytesA (no B twin of RtDeflKitA2), its proof word for word over B's image with
    RtEnvB0.wview_mrdA0: a writable range of the round trip's ASan image at B reads back as bytes *)
Definition rd_or0B (m : mem) (Q : Z) (i : nat) : byte :=
  match mrd asegs m (wa (Q + Z.of_nat i)) with Some b => b | None => Z_to_bv 8 0 end.

Lemma wr_at_bytesB : forall (m : mem) Q n, 0 <= n -> wr_at asegs m Q n ->
  exists bs : list byte, Z.of_nat (length bs) = n /\ bytes_at asegs m Q bs.
Proof.
  intros m Q n Hn (HQ & Hhi & HW).
  exists (map (rd_or0B m Q) (seq 0 (Z.to_nat n))).
  rewrite length_map, length_seq, Z2Nat.id by exact Hn. split; [reflexivity|].
  split; [exact HQ|]. split; [rewrite length_map, length_seq, Z2Nat.id by exact Hn; exact Hhi|].
  intros i Hi. rewrite length_map, length_seq in Hi.
  rewrite nth_error_map, (nth_error_nth' (seq 0 (Z.to_nat n)) 0%nat) by (rewrite length_seq; exact Hi).
  rewrite seq_nth by exact Hi. cbn [option_map]. rewrite Nat.add_0_l. unfold rd_or0B.
  destruct (RtEnvB0.wview_mrdA0 m (wa (Q + Z.of_nat i))) as [b Hb]; [apply HW; lia|].
  rewrite Hb. reflexivity.
Qed.

Section InflJA.
Context {CE__ : Ceiling} {AR__ : RMSA.AsanRes}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.
Hypothesis MR_P : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtJMcpsPB.mr_pcl vmgrow_stable MR RT.
Hypothesis MALLC : malloc_coreJ step nexit silent MR RT PRG.ps_so RMSA.a_malloc_k.   (*         r2: B's trivial core *)
Hypothesis SM0 : stack_malloc_contractVF RT 0. (* [A6] the F contract, as RtInflJG r2u and the AMEND-6 tops *)
Hypothesis MALLOCV : malloc_contractV_gen RT.
Hypothesis MCPY : memcpy_icontractV RT e_asan_memcpy.
Hypothesis ADLER32 : adler32_specA.
Hypothesis LOOPF : forall fl, 0 <= fl <= 6 -> loopL_okA RT fl.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation zA := (RMSA.rzc_specA cu u2win).
(** the plain row's model facts of one call (IBrRT.zfacts, its Section hypothesis there too) *)
Hypothesis ZFACTS : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.IBrRT.zfacts.
(** the cost: the call's window and e2's cost fit [icost] (the cost table's) *)
Variable icost : Z -> Z -> Z.
Hypothesis ICOST_OK : forall (i : GR.istate RMSp.gptr) x s_z inp room fl, IREL2 i x s_z ->
  mcost (i_wszPA fl inp x room) <= icost (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtLoop.rlen inp) room. (* [A6] *)
(** [A6] the call's charge at AX: e3 AMEND-6's window term, read off the model's own ask *)
Definition ichgA (i : GR.istate RMSp.gptr) (inp : list Z) (room fl : Z) (_ : Z * GR.istate RMSp.gptr * Z * list Z) : Z :=
  match RMSp.iask i inp room fl with Some n => mcost n | None => 0 end.

Theorem inflate_JMA : IJS.inflate_JMstmtA step nexit silent MR RT cu u2win IRA.isrA IRA.isownA icost ichgA. (* [A6] *)
Proof using CE__ AR__ step nexit silent MR RT AF MR_mat MR_P MALLC SM0 MALLOCV MCPY ADLER32 LOOPF cu u2win ZFACTS icost ICOST_OK.
  unfold IJS.inflate_JMstmtA.
  intros fl Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m S P Q
    room base i inp p1 p2 lo s.
  intros RFL H0 H1 H2 FC PUB ISR LVP SOK ENV UW BYT BYTF INP WR Q0 INQ SEP RIN RRM LVM CR.
  pose proof (IRA.isrA_facts i m S ISR) as (WBR & WLEN).
  pose proof ISR as (x & s_z & ZR & HR2 & HWz).
  pose proof HR2 as (IRz & ATz & ETR & EZS & SINVi & ZRNG).
  (* the totals at entry (IBrRT2's ETI / ETO / RTI / RTO) *)
  assert (ETI : IJS.RMP.zc_itin zA i = i_total_in za x).
  { unfold RMSA.rzc_specA. cbn [RMP.zc_itin]. unfold GR.i_tin. rewrite <- EZS. unfold the_zapi.
    cbn [i_total_in ZAI.zinst trZS SI.zs_total_in]. reflexivity. }
  assert (ETO : IJS.RMP.zc_itout zA i = i_total_out za x).
  { unfold RMSA.rzc_specA. cbn [RMP.zc_itout]. unfold GR.i_tout. rewrite <- EZS. unfold the_zapi.
    cbn [i_total_out ZAI.zinst trZS SI.zs_total_out]. reflexivity. }
  assert (RTI : 0 <= i_total_in za x < 2 ^ 64).
  { rewrite <- ETI. unfold RMSA.rzc_specA. cbn [RMP.zc_itin]. unfold GR.i_tin. destruct ZRNG as (R1 & _). exact R1. }
  assert (RTO : 0 <= i_total_out za x < 2 ^ 64).
  { rewrite <- ETO. unfold RMSA.rzc_specA. cbn [RMP.zc_itout]. unfold GR.i_tout. destruct ZRNG as (_ & R2 & _). exact R2. }
  (* the window's size, in both models (IBrRT2's EWS) *)
  assert (EWS : i_wszA x = 2 ^ SS.is_wbits (GR.ii_x i)).
  { unfold i_wszA. rewrite <- ETR. cbn [trIS SS.is_wbits].
    pose proof IRz as IR0. unfold ZTI.IREL, ZEUb.ICALL, ZEDb.IEQ in IR0. cbv zeta in IR0.
    destruct IR0 as (((_ & _ & _ & _ & _ & _ & _ & _ & WB0 & _) & _) & _). f_equal. first [exact WB0 | symmetry; exact WB0]. }
  (* the room's present bytes *)
  destruct (wr_at_bytesB m Q room ltac:(lia) WR) as (obs & LOB & BQ).
  set (old := map (fun b : byte => bv_unsigned b) obs).
  assert (TOB : to_bytes old = obs).
  { unfold old, to_bytes. rewrite map_map. rewrite <- (map_id obs) at 2. apply map_ext. intros b.
    apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range. }
  assert (LOLD : zlength old = room) by (unfold old, zlength; rewrite length_map; exact LOB).
  (* the stream's chunks, up to order *)
  assert (PCH : Permutation (map (RtEnvBX.oblk RMSp.gaddr) (IRA.isownA i))
                  (i_chunksN (IRA.iw_optA i) (RMSp.gaddr (GR.ii_s i)) (i_wszA x))).
  { rewrite EWS. exact (IRA.chA_perm i WLEN). }
  (* RtInflJG's pre *)
  assert (PRE : JG.inflG_pre RT RIA fl Σ ra sp gp tp s0 a0 a1 m S P Q (RMSp.gaddr (GR.ii_s i)) (IRA.iw_optA i) base inp old
                  x room p1 p2 lo).
  { unfold JG.inflG_pre.
    split; [exact RFL|]. split; [exact H0|]. split; [exact H1|]. split; [exact H2|].
    split; [rewrite <- ETI, <- ETO; exact PUB|].
    split; [unfold IRA.chA in ZR; rewrite <- EWS in ZR; exact ZR|].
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
  assert (HOK : GR.izc_ok inp room = true).
  { unfold GR.izc_ok. unfold RtLoop.rlen in RIN. apply andb_true_iff. split; [apply andb_true_iff; split|].
    - apply Z.ltb_lt. lia.
    - apply Z.leb_le. lia.
    - apply Z.ltb_lt. lia. }
  assert (HC : GR.izc i inp room = trZC (ZAI.zi_zcall (ZRG.pad_in x inp) x (ZI.zlength inp) room)).
  { rewrite (ZRG.zcallP_fl inp x room (proj1 RTI)). unfold GR.izc, ZRG.zi_zcallP, trZC.
    cbn [ZI.zc_input ZI.zc_avail_out ZI.zc_strm].
    rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.IBrRT.bytes_mod_id inp BYTF), EZS. reflexivity. }
  assert (HZC : ZES.ZC (ZAI.zi_zcall (ZRG.pad_in x inp) x (ZI.zlength inp) room)).
  { rewrite (ZRG.zcallP_fl inp x room (proj1 RTI)). unfold ZES.ZC, ZRG.zi_zcallP. cbn [ZI.zc_input ZI.zc_avail_out].
    unfold ZI.zlength, RtLoop.rlen in *. split; [lia|]. split; [lia| exact BYTF]. }
  (* the size the call asks for is the window RtInflJG grants (IBrRT2's ASZ, at i_wszPA) *)
  assert (ASZ : forall n, snd (SH.inflate_p SS.ivar_ref None (GR.ii_x i) (GR.izc i inp room) fl) = Some n ->
                n = i_wszPA fl inp x room).
  { intros n EA.
    pose proof (call_cpre i x s_z inp room (ZRG.pad_in x inp) (ZI.zlength inp) room HR2 HOK HC HZC) as CP.
    pose proof (tr_inflate_p (ZTI.wans_g (fun _ => 0) true) s_z (ZAI.zi_zcall (ZRG.pad_in x inp) x (ZI.zlength inp) room) fl CP)
      as (_ & TR).
    assert (NN : ZTI.wans_g (fun _ => 0) true <> None) by (unfold ZTI.wans_g; discriminate).
    specialize (TR (or_introl NN)).
    pose proof (ask_n_wbits (ZTI.wans_g (fun _ => 0) true) (GR.ii_x i) (GR.izc i inp room) fl n EA) as N1.
    rewrite <- ETR, HC in N1. rewrite TR in N1. cbn [fst trIS SS.is_wbits] in N1.
    pose proof HR2 as (HIR & HT & _ & _ & HSI & HG).
    destruct (izc_facts i inp room HOK HG) as [ZC N4].
    rewrite <- ETR in HSI. rewrite HC in ZC, N4.
    pose proof (spec_post (ZTI.wans_g (fun _ => 0) true) (trIS s_z) (trZC (ZAI.zi_zcall (ZRG.pad_in x inp) x (ZI.zlength inp) room))
                  fl HSI ZC N4) as [[[[SR _] _] _] _].
    rewrite TR in SR. cbn [fst] in SR. destruct SR as (_ & _ & _ & _ & _ & _ & _ & _ & WRB & _). cbn [trIS SS.is_wbits] in WRB.
    destruct (WF.zi_stepG_fl fl s_z x (ZRG.pad_in x inp) (ZI.zlength inp) room (fun _ => 0) true HIR HT HZC)
      as (s_c' & EZ & IR1 & _).
    cbv zeta in EZ, IR1.
    unfold i_wszPA. rewrite zi_inflatePA_P, (ZRG.zi_inflateP_fl fl inp x room true (proj1 RTI)), EZ. cbn [fst].
    unfold i_wszA. cbn [ZAI.iz_s].
    unfold ZTI.IREL, ZEUb.ICALL, ZEDb.IEQ in IR1. cbv zeta in IR1.
    destruct IR1 as (((_ & _ & _ & _ & _ & _ & _ & _ & WB1 & _) & _) & _). cbn [ZAI.iz_s] in WB1.
    first [rewrite <- WB1 | rewrite WB1]. rewrite N1. apply mul32_shl_powA. exact WRB. }
  assert (ASK : RMSp.iask i inp room fl
                = if i_wantsPA_fl fl inp x room (IRA.iw_optA i) then Some (i_wszPA fl inp x room) else None).
  { rewrite iask_eq. unfold iaskL. rewrite HOK. unfold i_wantsPA_fl, IRA.iw_optA.
    destruct (GR.ii_w i) as [pw|] eqn:EW; cbn [negb option_map].
    - rewrite andb_false_r. reflexivity.
    - rewrite andb_true_r. rewrite zi_wantsPA_P, (ZRG.zi_wantsP_fl fl inp x room (proj1 RTI)).
      pose proof (ask_agree i x s_z inp room fl (ZRG.pad_in x inp) (ZI.zlength inp) room HR2 HOK HC HZC (fun _ => 0)) as (AG & _).
      destruct (snd (SH.inflate_p SS.ivar_ref None (GR.ii_x i) (GR.izc i inp room) fl)) as [n|] eqn:EA.
      + rewrite (ASZ n eq_refl). rewrite (proj1 AG ltac:(discriminate)). reflexivity.
      + destruct (WF.zi_wantsG_fl fl (ZRG.pad_in x inp) x (ZI.zlength inp) room) eqn:EWW; [|reflexivity].
        exfalso. exact ((proj2 AG eq_refl) eq_refl). }
  (* the post, from RtInflJG's at the same model result (route (A)'s step; IBrRT2's POSTOK) *)
  assert (POSTOK : forall (a : option (RMSp.gptr * list Z)) (w' : option Z) s' Σ' ms',
    (i_wantsPA_fl fl inp x room (IRA.iw_optA i) = true ->
       exists g0 wj0, a = Some (g0, wj0) /\ w' = Some (RMSp.gaddr g0)) ->
    (i_wantsPA_fl fl inp x room (IRA.iw_optA i) = false -> a = None /\ w' = IRA.iw_optA i) ->
    JG.inflG_post RT RIA fl Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m S P Q (RMSp.gaddr (GR.ii_s i))
      (IRA.iw_optA i) base inp old x room s w' s' Σ' ms' ->
    IJS.inflJ_post RT cu u2win IRA.isrA IRA.isownA ichgA Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m S P Q
      room fl base i inp (RMSp.ic_at i inp room a fl) s' Σ' ms'). (* [A6] *)
  { intros a w' s' Σ' ms' HAT HAF POST.
    pose proof ASK as ASK'. rewrite iask_eq in ASK'.
    assert (HAgr : GR.ii_w i = None -> snd (SH.inflate_p SS.ivar_ref None (GR.ii_x i) (GR.izc i inp room) fl) <> None ->
                   exists pw jw, a = Some (pw, jw)).
    { intros EW NA.
      assert (EWT : i_wantsPA_fl fl inp x room (IRA.iw_optA i) = true).
      { unfold i_wantsPA_fl, IRA.iw_optA. rewrite EW. cbn [option_map]. rewrite andb_true_r.
        rewrite zi_wantsPA_P, (ZRG.zi_wantsP_fl fl inp x room (proj1 RTI)).
        pose proof (ask_agree i x s_z inp room fl (ZRG.pad_in x inp) (ZI.zlength inp) room HR2 HOK HC HZC (fun _ => 0))
          as (AG & _).
        exact (proj1 AG NA). }
      destruct (HAT EWT) as (g0 & wj0 & -> & _). exists g0, wj0. reflexivity. }
    assert (HAz : GR.ii_w i = None -> iaskL i inp room fl <> None -> a <> None).
    { intros EW NA. unfold iaskL in NA. rewrite HOK, EW in NA. cbn [negb] in NA.
      destruct (HAgr EW NA) as (pw & jw & ->). discriminate. }
    pose proof (istep i x s_z inp room fl (ZRG.pad_in x inp) (ZI.zlength inp) room HR2 HOK HC HZC a HWz HAgr) as IST.
    pose proof (ZFACTS i inp room a fl x s_z HR2 (IRA.isrA_head i m S ISR) HOK HAz) as ZF.
    cbv zeta in IST.
    destruct (zstepL i inp room a fl) as [[[[i1 used] outb] rc] msg] eqn:EZL.
    destruct (WF.zi_inflate_fl fl (ZRG.pad_in x inp) x (ZI.zlength inp) room true) as [[[[x1 ai1] ao1] bs] rc1] eqn:EWF.
    destruct IST as (ERC & EOB & EUS & EAO & ESS & ESW & (s_z1 & HR21)).
    destruct ZF as (ZRC & ZOB & ZUS & ZOL & ZTO & ZTI).
    assert (EIC : RMSp.ic_at i inp room a fl = (rc, i1, used, outb)).
    { unfold RMSp.ic_at. rewrite (zstep_eq i inp room a fl), EZL. reflexivity. }
    rewrite EIC.
    (* RtInflJG's post at the same result *)
    unfold JG.inflG_post in POST.
    destruct POST as (ESO & p1' & p2' & ni' & POST).
    rewrite zi_inflatePA_P, (ZRG.zi_inflateP_fl fl inp x room true (proj1 RTI)), EWF in POST.
    cbv beta iota in POST.
    destruct POST as ((m' & RSF & AFT & PRES & PUB' & ENI & ZR' & BQ') & LV' & FR' & SP' & VS' & CR').
    (* the stream's chunks after the call (IBrRT2's EWS1 / EBLK) *)
    assert (EWS1 : i_wszA x1 = 2 ^ SS.is_wbits (GR.ii_x i1)).
    { pose proof HR21 as (IR21 & _ & ETR1 & _). unfold i_wszA. rewrite <- ETR1. cbn [trIS SS.is_wbits].
      unfold ZTI.IREL, ZEUb.ICALL, ZEDb.IEQ in IR21. cbv zeta in IR21.
      destruct IR21 as (((_ & _ & _ & _ & _ & _ & _ & _ & WB2 & _) & _) & _). f_equal. first [exact WB2 | symmetry; exact WB2]. }
    assert (EBLK : i_chunksN w' (RMSp.gaddr (GR.ii_s i)) (i_wszA x1) = IRA.chA i1).
    { unfold IRA.chA, IRA.iw_optA. rewrite ESS, EWS1, ESW.
      destruct (i_wantsPA_fl fl inp x room (IRA.iw_optA i)) eqn:EWW.
      - destruct (HAT eq_refl) as (g0 & wj0 & -> & ->).
        destruct (GR.ii_w i) as [pw|] eqn:EW.
        + exfalso. unfold i_wantsPA_fl, IRA.iw_optA in EWW. rewrite EW in EWW. cbn [option_map] in EWW.
          rewrite andb_false_r in EWW. discriminate EWW.
        + rewrite ASK'. reflexivity.
      - destruct (HAF eq_refl) as (-> & ->). unfold IRA.iw_optA.
        destruct (GR.ii_w i) as [pw|] eqn:EW; [reflexivity|]. rewrite ASK'. reflexivity. }
    pose proof (IRA.isrA_of_rep i1 x1 s_z1 m' S ltac:(rewrite <- EBLK; exact ZR') HR21) as ISR1.
    pose proof (IRA.isrA_facts i1 m' S ISR1) as (_ & WLEN1).
    pose proof (IRA.chA_perm i1 WLEN1) as PCH1.
    assert (EIN : ZI.zlength (ZI.zc_input (ZAI.zi_zcall (ZRG.pad_in x inp) x (ZI.zlength inp) room)) = RtLoop.rlen inp).
    { rewrite (ZRG.zcallP_fl inp x room (proj1 RTI)). reflexivity. }
    rewrite EIN in EUS. subst outb.
    assert (E1 : IJS.RMP.zc_itin zA i1 = i_total_in za x1).
    { pose proof HR21 as (_ & _ & _ & EZS1 & _).
      unfold RMSA.rzc_specA. cbn [RMP.zc_itin]. unfold GR.i_tin. rewrite <- EZS1. unfold the_zapi.
      cbn [i_total_in ZAI.zinst trZS SI.zs_total_in]. reflexivity. }
    assert (E2 : IJS.RMP.zc_itout zA i1 = i_total_out za x1).
    { pose proof HR21 as (_ & _ & _ & EZS1 & _).
      unfold RMSA.rzc_specA. cbn [RMP.zc_itout]. unfold GR.i_tout. rewrite <- EZS1. unfold the_zapi.
      cbn [i_total_out ZAI.zinst trZS SI.zs_total_out]. reflexivity. }
    unfold IJS.inflJ_post. cbv beta iota zeta.
    split.
    { exists m'. split; [rewrite ERC; exact RSF|]. split; [exact AFT|].
      split.
      { intros av AC OUT. apply (PRES av AC). eapply outside_perm; [| exact OUT].
        unfold IJS.oiv, ZS_SIZEOF.
        apply Permutation_app_head.
        exact (Permutation_map (fun c => (fst c, fst c + snd c)) PCH). }
      split; [exact ISR1|].
      split.
      { exists p1', p2'. rewrite E1, E2.
        replace (P + used) with ni' by (unfold ZI.zlength, RtLoop.rlen in *; lia).
        replace (RtLoop.rlen inp - used) with ai1 by (unfold RtLoop.rlen in *; lia).
        replace (room - RtLoop.rlen bs) with ao1 by (unfold ZI.zlength, RtLoop.rlen in *; lia).
        exact PUB'. }
      split.
      { destruct (ZRA.zr_iA_stream m' S _ x1 ZR') as (j64 & J64).
        assert (ALL : rw_cells asegs m' S (zs_pub ni' ai1 (i_total_in za x1) (Q + zlength bs) ao1 (i_total_out za x1) p1' p2'
                                            ++ [CB 64 j64])).
        { apply (proj2 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Malloc.Malloc_ifaceP.rw_cells_app asegs m' S _ _)). split; [exact PUB'| exact J64]. }
        destruct (rw_cells_forget asegs m' _ _ ALL) as (j & Hj). exists j. exact Hj. }
      { assert (LO : (length bs <= length old)%nat) by (unfold RtLoop.rlen, zlength in *; lia).
        rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.IBrRT.zstore0_appU bs old LO) in BQ'. unfold to_bytes in BQ'.
        rewrite map_app in BQ'.
        apply (proj1 (bytes_at_app _ m' Q _ _)) in BQ'. destruct BQ' as (OB & _). exact OB. } }
    split; [exact ZOB|].
    split; [eapply Permutation_trans; [exact LV'| rewrite EBLK; apply Permutation_app_tail; apply Permutation_sym; exact PCH1]|].
    split; [exact FR'|]. split; [exact SP'|]. split; [exact VS'|].
    split.
    { (* [A6] the charge is the window term: ASK ties the model's ask to the machine's want and size *)
      unfold ichgA. rewrite ASK. pose proof (mcost_nonneg_a (i_wszPA fl inp x room)) as MN.
      destruct (i_wantsPA_fl fl inp x room (IRA.iw_optA i)); unfold zlength, RtLoop.rlen in *; lia. }
    split; [exact ZRC|]. split; [exact ZUS|]. split; [exact ZOL|].
    split.
    { intros N1 N2 N3. unfold RMSA.rzc_specA. cbn [RMP.zc_itin]. exact (ZTI N1 N2 N3). }
    { intros N1 N2 N3. unfold RMSA.rzc_specA. cbn [RMP.zc_itout]. exact (ZTO N1 N2 N3). } }
  assert (EE : IJS.INFL_ENTRY = e_inflate) by (vm_compute; reflexivity).
  rewrite EE.
  unfold RMSA.rzc_specA. cbn [RMP.zc_icall]. rewrite ASK.
  destruct (i_wantsPA_fl fl inp x room (IRA.iw_optA i)) eqn:EWANT.
  - eapply JM_mono.
    { exact (JG.inflate_JgA_ask step nexit silent MR RT AF MR_mat MR_P MALLC SM0 MALLOCV MCPY ADLER32 LOOPF
               (fun q wj => RMSp.ic_at i inp room (Some (q, wj)) fl) [] RIA eq_refl fl Σ ra sp gp tp t0 t1 t2 s0 s1
               a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F (mkFc fc FC) m S P Q (RMSp.gaddr (GR.ii_s i))
               (IRA.iw_optA i) base inp old x room p1 p2 lo s PRE EWANT). }
    intros r s' Σ' ms' (p & -> & POST).
    apply (POSTOK _ (Some p) s' Σ' ms'); [| intros E; discriminate E| exact POST].
    intros _. exists (RMSA.bA p, p), (SM.fit (i_wszPA fl inp x room) []). split; reflexivity.
  - eapply JM_mono.
    { exact (JG.inflate_JgA_noask step nexit silent MR RT AF MR_mat MR_P SM0 MCPY ADLER32 LOOPF
               (RMSp.ic_at i inp room None fl) RIA eq_refl fl Σ ra sp gp tp t0 t1 t2 s0 s1
               a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F (mkFc fc FC) m S P Q (RMSp.gaddr (GR.ii_s i))
               (IRA.iw_optA i) base inp old x room p1 p2 lo s PRE EWANT). }
    intros r s' Σ' ms' (-> & POST).
    apply (POSTOK None (IRA.iw_optA i) s' Σ' ms'); [intros E; discriminate E| intros _; split; reflexivity| exact POST].
Qed.
End InflJA.
