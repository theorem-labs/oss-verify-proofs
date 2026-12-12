(** * W5U.U.IDcRTGU - the U twin (UBSan round-trip image RtImageU) of plain live              (unit-d's RT-form compress
    family), drafted by                                        imports to the U kits and W5U/U/Zc_ifaceR, psegs ->
    usegs, the names U Zc_iface also defines -> their R forms, addresses by the per-function map; every proof
    kept verbatim (the ones that fail on the UBSan code become G units).  NEW. *)

(* unit-d            ((R'),           s3:           's ovl/mr RtM2ZDefs r10): the room's whole block's writability [wr_at usegs m (RMSp.gaddr pq) kq] ends the pre and the post (                ). *)
(* unit-d            (          s1 /        s2: deflate is fed any number of bytes; streaming-file mode a whole file, up to 2^63 - 1): the input-total conjunct is `< 2 ^ 64` (was 2^32), on M0J/DRebase64's dm0w_call64 / dm0w_call_tot64 (                 ). *)
(* unit-d            (          s1: the output-total premise is false at every size): on               's W3 rebase (M0J/DRebaseStmt.dm0w, DRebaseDone.dm0w_call: one call with NO output-total premise) and unit-d's M0J/DRebaseFaces (                  ). *)
(* mmap-port            r2 (                's RtM2ZDefs         ; unit-d's pkg-a1-ud-r1 cut IDcRT the same way):
   r1 dd560073 with rt_deflate_specUG's pre losing the (b) / (c) total conjunct, the post's totals mod 2^64, and the
   no-wrap totals as the pre's NAMED last conjunct (M0's dm0_call_tot is at 2^32 for the input). *)
(* mmap-port            (           the one "G switch" package, coordinated by mmap-port): DRAFT of M0J/IDcRT's
   rt_deflate_br (unit-d's deflate arm) at the G stream rep ZL2W/RtM0DRepG, IDcRT's text with
   - its NAMED conjunct IRelCallL0.rt_bi_g 15 8 (snd ds) GONE from the pre (D6's walk invariant at every geometry is
     RtM0DRepGU.dsrG_elim's Dinv6G.dinvq6G, with no size pin);
   -             's D6 at G (ZL2D6/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Dp6_stmtG.deflate_in_stmtG, a DRAFT, 8cc5e7be) as the section hypothesis [HTOP]
     (Dp6_closedG proves it; then this arm closes by application);
   - the path at the state's geometry (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Dp6_pathiGU.defl_pathGU_intro), the post facts at dinvq6G (DJunk6G.dinvq6G_core /
     deflate_core_dinv6G), the call's rep (ZL2D6/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2D6.Dp6_witGU.drep_callW, IDcRT's drep_call at G);
   - the blocks at the RT state's geometry (Zg_dend2G.zd_blocksG at RtM0DRepGU.gWS / gHS / gLB), and the rebuilt rep by
     RtM0DRepGU.dsrG_intro, whose size link is [dm0_dszW] (dm0's geom_rel through the junk relation's clean fields).
   Everything else is IDcRT's proof text.  NOT a REPLACE yet (header: unit-d).  NEW (draft). *)
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr Mem Cells Step FP Frame Ceiling Exec Nodes ITree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec Require Import Prelim Stdio Prog ZApi ZInst Monad ZHarness.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.MallocU.RMalloc_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.MallocU.RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import Rnd.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Drv_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zs_rtz.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_zrd.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dinit_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zr_dinit_tailSG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_dend2G.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Dp6_pathGU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Dp6_stmtG.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Dp6_pathiGU.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2D6.Dp6_witGU.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.ZIface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateSafe.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.Deflate.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateTaintRel.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateTaintCallG.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Gz Require Import GzRel GzContracts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtMProg ubsan_agrees.ZL2.DhRt.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.D4dLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require Import RtImageU RtEnvLXU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtWrBytesU RtM0DRepU RtM0DRepGU.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DM0Pure.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DM0G.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DCallRT.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DCallRTG.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DJunk6G.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DM0Tot.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.Dinv6G.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Bridge.IRelDefl.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.DInstance.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Bridge.IRelCallM5T.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DRebaseStmt.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DRebaseFaces.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DRebaseDone.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DRebase64.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.Tr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.TrLeaveU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.IRepU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.IBrEnvU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.IBrRTU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.IBeRTU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.IDeRTU.
(* kitfix4 alias stage: Module RMSp := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec expanded *)
(* kitfix4 alias stage: Module RDR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepU expanded *)
(* kitfix4 alias stage: Module RG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU expanded *)
(* kitfix4 alias stage: Module DMP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DM0Pure expanded *)
(* kitfix4 alias stage: Module DRW := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DRebaseStmt expanded *)
(* kitfix4 alias stage: Module DRF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DRebaseFaces expanded *)
(* kitfix4 alias stage: Module DRD := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DRebaseDone expanded *)
(* kitfix4 alias stage: Module DR64 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DRebase64 expanded *)
(* kitfix4 alias stage: Module M0G := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DM0G expanded *)
(* kitfix4 alias stage: Module DCR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DCallRT expanded *)
(* kitfix4 alias stage: Module DCRG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DCallRTG expanded *)
(* kitfix4 alias stage: Module DJ6G := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DJunk6G expanded *)
(* kitfix4 alias stage: Module DI6G := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.Dinv6G expanded *)
(* kitfix4 alias stage: Module IRD := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Bridge.IRelDefl expanded *)
(* kitfix4 alias stage: Module DTR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateTaintRel expanded *)
(* kitfix4 alias stage: Module DTC := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateTaintCallG expanded *)
(* kitfix4 alias stage: Module DIn := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.DInstance expanded *)
(* kitfix4 alias stage: Module DSt := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState expanded *)
(* kitfix4 alias stage: Module D4L := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.D4dLoop expanded *)
(* kitfix4 alias stage: Module P6iG2 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Dp6_pathiGU expanded *)
(* kitfix4 alias stage: Module W6 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2D6.Dp6_witGU expanded *)
(* kitfix4 alias stage: Module ZIf := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.ZIface expanded *)
(* kitfix4 alias stage: Module DSf := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateSafe expanded *)
(* kitfix4 alias stage: Module DDf := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.Deflate expanded *)
(* kitfix4 alias stage: Module M5T := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Bridge.IRelCallM5T expanded *)
Import ListNotations.
Open Scope Z_scope.
Local Notation usegs := RtImageU.rtu_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
#[local] Transparent the_zapi.

(** dm0 links the W5R state's sizes to the RT state's geometry: geom_rel (dst_rel's first part) through the junk
    relation's clean fields *)
Lemma dm0_dszW : forall sa t, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DM0Pure.dm0 sa t -> dszG sa (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gWS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gHS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gLB t).
Proof.
  intros sa t H. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DM0Pure.dm0, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DM0G.dm0G in H.
  destruct H as (w & mm & s0 & po & pi & _ & (D & _) & (DR & _) & _).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateTaintCallG.DQ_cleanG _ _ D) as EC.
  destruct DR as (GR & _). destruct GR as (_ & _ & _ & GW & _ & _ & GH & _ & _ & GL & _).
  unfold dszG, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gWS, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gHS, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gLB.
  split; [| split].
  - rewrite <- GW. apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateTaintRel.clean_eq_fieldT OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.ds_w_size _ _ EC); reflexivity.
  - rewrite <- GH. apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateTaintRel.clean_eq_fieldT OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.ds_hash_size _ _ EC); reflexivity.
  - rewrite <- GL. apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateTaintRel.clean_eq_fieldT OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.ds_lit_bufsize _ _ EC); reflexivity.
Qed.

(** the size link at dm0w: dm0_dszW at the zeroed pair; the sizes and the geometry are stream-free *)
Lemma dm0w_dszW : forall sa t, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DRebaseStmt.dm0w sa t -> dszG sa (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gWS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gHS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gLB t).
Proof.
  intros sa t (H & _). pose proof (dm0_dszW _ _ H) as D.
  rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DRebaseFaces.tz_back sa). apply dszG_set_strm. exact D.
Qed.

Lemma DSTG_io_backW : forall m L s ni no, DSTG m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2D6.Dp6_witGU.dl_ioW L ni no) s -> DSTG m L s.
Proof.
  intros m L s ni no [HA HB0 HC HD Hlt Hdt Hbt Hblc Hheap Hdep Hwin Hprev Hhead Hpend Hlens Hlay Hgeo].
  destruct L as [LS LAs LAw LAp LAh LAb LNI LNO]. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2D6.Dp6_witGU.dl_ioW in *. cbn [dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab] in *.
  constructor; [exact HA| exact HB0| exact HC| exact HD| exact Hlt| exact Hdt| exact Hbt| exact Hblc| exact Hheap
               | exact Hdep| exact Hwin| exact Hprev| exact Hhead| exact Hpend| exact Hlens| | exact Hgeo].
  destruct Hlay. constructor; cbn [dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab] in *; assumption.
Qed.

(** the stream's blocks: dsownG in lx_env's terms is W5R's zd_blocksG at the RT state's sizes, reversed *)
Lemma dsownRG_perm : forall (b : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.dblk) t L, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepU.dblk_at OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.gptr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.gaddr b L ->
  Permutation (map rblk (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.dsownG OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.gptr (Some b, t))) (zd_blocksG (dbp b) L (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gWS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gHS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gLB t)).
Proof.
  intros [[[[[p0 a0] [p1 a1]] [p2 a2]] [p3 a3]] [p4 a4]] t L (E0 & E1 & E2 & E3 & E4).
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.gaddr in *. cbn [snd] in E0, E1, E2, E3, E4. subst.
  rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.dsownG_some. unfold zd_blocksG, dbp, rblk. cbn [fst snd map].
  change [(p4, dl_Ab L, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gLB t * 4); (p3, dl_Ah L, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gHS t * 2); (p2, dl_Ap L, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gWS t * 2);
          (p1, dl_Aw L, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gWS t * 2); (p0, dl_As L, 5968)]
    with (rev [(p0, dl_As L, 5968); (p1, dl_Aw L, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gWS t * 2); (p2, dl_Ap L, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gWS t * 2);
               (p3, dl_Ah L, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gHS t * 2); (p4, dl_Ab L, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gLB t * 4)]).
  apply Permutation_rev.
Qed.

(** IDcRT.m2f_of *)
Lemma m2f_ofG : forall f, 0 <= f <= 5 -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Bridge.IRelCallM5T.m2f f.
Proof.
  intros f Hf. assert (E : f = 0 \/ f = 1 \/ f = 2 \/ f = 3 \/ f = 4 \/ f = 5) by lia.
  destruct E as [->|[->|[->|[->|[->| ->]]]]].
  - left. reflexivity.
  - right. right. left. reflexivity.
  - right. right. right. left. reflexivity.
  - right. right. right. right. left. reflexivity.
  - right. left. reflexivity.
  - right. right. right. right. right. reflexivity.
Qed.

Section DcG.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation z := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.rzc_spec cu u2win).
Variable dcstk : Z.
Hypothesis DCSTK : dcstk = Z_DEFLATE_STACK.
(**             's D6 at G (Dp6_closedG proves it) *)
Hypothesis HTOP : deflate_in_stmtG.

Local Notation call := (call_contract usegs rt_env rt_frame).

(** IDcRT.rt_deflate_specU at the G rep, with no named geometry conjunct *)
Definition rt_deflate_specUG : Prop :=
  forall (O1 O2 : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.gptr * Z)) (pq : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.gptr) (kq : Z) (ds : option OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.dblk * OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepU.RDf.DSt) (S P Q room fl : Z)
         (din : list Z) (p1 p2 : list byte),
  call Z_DEFLATE_PC dcstk ((O1 ++ (pq, kq) :: O2) ++ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.dsownG OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.gptr ds) (zc_dcall z ds din room fl)
    [(S, S + 112)] (fp_of OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.gaddr (O1 ++ O2))
    (fun r => (O1 ++ (pq, kq) :: O2) ++ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.dsownG OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.gptr (snd (fst (fst r))))
    (fun c s m sp a0 a1 _ _ _ _ _ _ =>
       a0 = wz S /\ a1 = wz fl /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.dsrG OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.gptr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.gaddr ds m S
       /\ rw_cells usegs m S (zs_pub P (rlen din) (zc_dtin z ds) Q room (zc_dtout z ds) p1 p2)
       /\ bytes_at usegs m P (zbytesU din) /\ Forall (fun x => 0 <= x < 256) din /\ rt_client c s sp P (rlen din)
       /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.gaddr pq <= Q /\ Q + room <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.gaddr pq + kq /\ wr_at usegs m Q room
       /\ bv_unsigned sp <= S /\ 0 <= rlen din < 2 ^ 31 /\ 0 <= room < 2 ^ 32 /\ 0 <= fl <= 5
       /\ 0 <= P /\ P + rlen din < 2 ^ 64 /\ 0 <= Q /\ Q + room < 2 ^ 64
       /\ 0 < room < 2 ^ 31
       /\ (rt_client c s sp S 112 /\ S mod 8 = 0) /\ P + rlen din <= bv_unsigned sp - dcstk
       /\ zc_dtin z ds + rlen din < 2 ^ 64 /\ wr_at usegs m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.gaddr pq) kq)
    (fun r s' m' a0' =>
       let '(rc, ds1, used, made) := r in
       a0' = rwintU rc /\ - 2 ^ 31 <= rc < 2 ^ 31 /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.dsrG OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.gptr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.gaddr ds1 m' S
       /\ zc_dtin z ds1 = (zc_dtin z ds + used) mod 2 ^ 64 /\ zc_dtout z ds1 = (zc_dtout z ds + rlen made) mod 2 ^ 64
       /\ (exists p1' p2' : list byte,
             rw_cells usegs m' S (zs_pub (P + used) (rlen din - used) (zc_dtin z ds1) (Q + rlen made) (room - rlen made)
                                       (zc_dtout z ds1) p1' p2'))
       /\ bytes_at usegs m' Q (zbytesU made) /\ Forall (fun x => 0 <= x < 256) made
       /\ 0 <= used <= rlen din /\ rlen made <= room /\ (exists j : list byte, rw_cells usegs m' S [CB 112 j])
       /\ wr_at usegs m' (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.gaddr pq) kq).

Theorem rt_deflate_brG : rt_deflate_specUG.
Proof using CE__ RN__ cu u2win dcstk DCSTK HTOP.
  unfold rt_deflate_specUG, call_contract.
  intros O1 O2 pq kq ds S P Q room fl inp p1 p2.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo.
  intros ENV PRE LOSP SP16 FRM.
  destruct PRE as (-> & -> & DSR & PUB & BYT & BYTF & CLP & PQ1 & PQ2 & WR & SPS & RIN & RRM & RFL & P0 & P64 & Q0 & Q64
                   & RM0 & (CLI & S8) & PSTK & TIN64 & WPQ).
  assert (FL5 : fl <= 5) by (clear - RFL; lia).
  assert (DIN31 : rlen inp < 2 ^ 31) by (clear - RIN; lia).
  destruct ds as [ob t].
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.dsrG_elim OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.gptr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.gaddr ob t m S DSR) as (b & L & sa & -> & DB & ES & DRQ & DC & DSZ & DM0 & DINV).
  subst S.
  (* the totals in the public part are the state's own *)
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DRebaseStmt.dm0w_totalin sa t DM0) as ETIt. destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DRebaseFaces.dm0w_tout sa t DM0) as (ETOw & TOnn).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.Dinv6G.dinvq6G_zok sa DINV) as ZOK.
  pose proof ZOK as (ZT1 & ZT2 & _).
  (* the env: zlib's blocks as W5R's zd_blocksG at the RT state's sizes *)
  assert (ENV' : (exists errv, ZLI.lx_env m s (zd_blocksG (dbp b) L (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gWS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gHS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gLB t))
                                 (map rblk (O1 ++ (pq, kq) :: O2) ++ rc_lb c) sp tp (rc_b c) lo errv (rc_canary c))
                 /\ lo <= bv_unsigned sp).
  { destruct ENV as ((errv & HP & REST) & LO). split; [| exact LO]. exists errv. split; [| exact REST].
    eapply RHEAP_perm; [exact HP|]. rewrite map_app. apply perm_mid. apply dsownRG_perm. exact DB. }
  destruct ENV' as ((errv & ENV') & LOSPe).
  pose proof ENV' as (HP & LXS & ZLS & SEW & SSP & AUX & SPB & B63 & STK & LOC & LOG & ERR & TP & MI).
  (* the room's present bytes *)
  destruct (RtWrBytesU.wr_at_u8arr m Q room ltac:(lia) WR) as (old & LOLD & UARR & OLDF).
  cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.ZIface.zs_total_in OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.ZIface.zs_total_out OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.zstrm_of_cs] in ZT1, ZT2.
  assert (ETI : zc_dtin z (Some b, t) = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.cs_total_in (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.ds_strm sa)).
  { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.rzc_spec. cbn [zc_dtin snd]. unfold rt_dtin. rewrite ETIt. apply Z.mod_small. exact ZT1. }
  assert (ETO : zc_dtout z (Some b, t) = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.cs_total_out (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.ds_strm sa)).
  { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.rzc_spec. cbn [zc_dtout snd]. unfold rt_dtout. symmetry. exact ETOw. }
  (* D6 runs on a floor just below its stack budget: the input lies under it *)
  set (lo' := bv_unsigned sp - dcstk).
  pose proof (stk_split usegs m lo lo' (bv_unsigned sp) STK ltac:(subst lo'; rewrite DCSTK in *; unfold Z_DEFLATE_STACK in *; lia))
    as (STKa & STKb).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2D6.Dp6_witGU.drep_callW m L sa inp P Q room (zc_dtin z (Some b, t)) (zc_dtout z (Some b, t)) p1 p2 DRQ PUB ETI ETO) as DREP0.
  pose proof (dszG_set_strm sa (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.DInstance.call_strm (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.ds_strm sa) inp room) _ _ _ DSZ) as DSZ0.
  assert (DIN0 : din m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2D6.Dp6_witGU.dl_ioW L P Q) inp) by exact BYT.
  assert (DOUT0 : dout m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2D6.Dp6_witGU.dl_ioW L P Q) (map (fun x => Z_to_bv 8 x) old) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.ds_strm (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2D6.Dp6_witGU.dc_stateW sa inp room))).
  { unfold dout, outv. cbn [dl_NO OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2D6.Dp6_witGU.dl_ioW OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2D6.Dp6_witGU.dc_stateW OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.ds_strm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.set_strm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.DInstance.call_strm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.cstrm_of_call OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.cs_out_rev
                            rev zb8 map length skipn app]. exact UARR. }
  pose proof (relro_clean_of_zl _ ZLS) as RC.
  pose proof alloc_ceiling_range as CR.
  destruct b as [[[[b0 b1] b2] b3] b4].
  assert (RBR : forall x, In x (zd_blocksG (dbp (b0, b1, b2, b3, b4)) L (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gWS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gHS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gLB t)
                               ++ map rblk (O1 ++ (pq, kq) :: O2) ++ rc_lb c) ->
                  0 < blk_addr x /\ blk_addr x + blk_size x <= lo
                  /\ (blk_addr x + blk_size x <= 0x10000 \/ 0x40000 <= blk_addr x)).
  { intros x Hx. pose proof (RHEAP_block_range_proof _ _ _ _ HP Hx) as (R1 & R2 & R3 & R4 & R5).
    split; [exact R1|]. split; [clear - R4 LOC; lia| exact R5]. }
  assert (HPa : RHEAP s ((zd_blocksG (dbp (b0, b1, b2, b3, b4)) L (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gWS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gHS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gLB t)
                          ++ map rblk (O1 ++ (pq, kq) :: O2)) ++ rc_lb c) m)
    by (rewrite <- app_assoc; exact HP).
  assert (INR : In (rblk (pq, kq)) (map rblk (O1 ++ (pq, kq) :: O2))).
  { apply in_map. apply in_or_app. right. left. reflexivity. }
  (* the input range lies apart from every block of the call: it is in a caller block, heap-separate from them, or
     (RtEnvLX r3, mmap-port           ) it is empty and in the image's static data, which no heap block reaches (RBR's
     range facts); the stack disjunct contradicts the off-stack premise *)
  assert (ISEP : 0 < P /\ forall x, In x (zd_blocksG (dbp (b0, b1, b2, b3, b4)) L (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gWS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gHS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gLB t)
                                          ++ map rblk (O1 ++ (pq, kq) :: O2)) ->
                   blk_addr x + blk_size x <= P \/ P + rlen inp <= blk_addr x).
  { destruct CLP as [(CP1 & CP2)|[(bi & Hbi & BI1 & BI2)|(N0 & ST1 & ST2)]].
    - exfalso. rewrite DCSTK in PSTK. unfold Z_DEFLATE_STACK in PSTK. unfold rlen in *. lia.
    - pose proof (RBR bi ltac:(apply in_or_app; right; apply in_or_app; right; exact Hbi)) as (RIB0 & _).
      split; [lia|]. intros x Hx.
      pose proof (heap_sep _ _ _ _ x bi RHEAP_blocks_nodup_proof RHEAP_blocks_disjoint_proof HPa Hx Hbi) as SX.
      lia.
    - unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Layout.STATIC_SPLIT,
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Layout.GLOBALS_TOP in ST1, ST2.
      split; [lia|]. intros x Hx.
      assert (Hx' : In x (zd_blocksG (dbp (b0, b1, b2, b3, b4)) L (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gWS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gHS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gLB t)
                          ++ map rblk (O1 ++ (pq, kq) :: O2) ++ rc_lb c))
        by (rewrite app_assoc; apply in_or_app; left; exact Hx).
      pose proof (RBR x Hx') as (_ & _ & RX). lia. }
  destruct ISEP as (IP0 & ISEP).
  pose proof (ISEP (rblk (pq, kq)) ltac:(apply in_or_app; right; exact INR)) as SIR.
  pose proof (RBR (rblk (pq, kq)) ltac:(apply in_or_app; right; apply in_or_app; left; exact INR)) as RRB.
  assert (SEPB : forall y, In y (zd_blocksG (dbp (b0, b1, b2, b3, b4)) L (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gWS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gHS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gLB t)) ->
            (blk_addr y + blk_size y <= P \/ P + rlen inp <= blk_addr y)
            /\ (blk_addr y + blk_size y <= blk_addr (rblk (pq, kq)) \/ blk_addr (rblk (pq, kq)) + blk_size (rblk (pq, kq)) <= blk_addr y)
            /\ 0 < blk_addr y /\ blk_addr y + blk_size y <= lo
            /\ (blk_addr y + blk_size y <= 0x10000 \/ 0x40000 <= blk_addr y)).
  { intros y Hy. split; [| split].
    - exact (ISEP y ltac:(apply in_or_app; left; exact Hy)).
    - exact (heap_sep _ _ _ _ y (rblk (pq, kq)) RHEAP_blocks_nodup_proof RHEAP_blocks_disjoint_proof HP Hy
               ltac:(apply in_or_app; left; exact INR)).
    - apply RBR. apply in_or_app. left. exact Hy. }
  unfold zd_blocksG, dbp in SEPB.
  pose proof (SEPB _ ltac:(left; reflexivity)) as Yb. pose proof (SEPB _ ltac:(right; left; reflexivity)) as Yh.
  pose proof (SEPB _ ltac:(do 2 right; left; reflexivity)) as Yp. pose proof (SEPB _ ltac:(do 3 right; left; reflexivity)) as Yw.
  pose proof (SEPB _ ltac:(do 4 right; left; reflexivity)) as Ys. clear SEPB.
  unfold rblk, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.gaddr in SIR, RRB, Yb, Yh, Yp, Yw, Ys, PQ1, PQ2.
  cbn [blk_addr blk_size fst snd] in SIR, RRB, Yb, Yh, Yp, Yw, Ys, PQ1, PQ2.
  pose proof (RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; exact INR))
    as (_ & _ & _ & _ & RIMG).
  unfold rblk, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.gaddr in RIMG. cbn [blk_addr blk_size fst snd] in RIMG.
  (* D6's model premises at the call: the walk invariant at the state's own geometry *)
  pose proof DINV as ((DDs & PAT & _) & _).
  assert (EINP : map (fun v => v mod 256) inp = inp) by exact (bytes_mod_id inp BYTF).
  assert (ZCWF : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateSafe.dcall_wf (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.DInstance.dcall (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.ds_strm sa) inp room)).
  { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateSafe.dcall_wf, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.DInstance.dcall. cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.ZIface.zc_strm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.ZIface.zc_avail_out OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.ZIface.zc_input]. rewrite EINP.
    split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.Dinv6G.dinvq6G_zok sa DINV)|]. split; [lia|]. split; [unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.ZIface.zlength, rlen in *; lia|]. exact BYTF. }
  assert (HIL : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.ZIface.zlength (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.ZIface.zc_input (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.DInstance.dcall (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.ds_strm sa) inp room)) < 2 ^ 31).
  { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.DInstance.dcall. cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.ZIface.zc_input]. rewrite EINP. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.ZIface.zlength, rlen in *. lia. }
  assert (HAO : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.ZIface.zc_avail_out (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.DInstance.dcall (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.ds_strm sa) inp room) < 2 ^ 31) by (unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.DInstance.dcall; cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.ZIface.zc_avail_out]; lia).
  assert (HFL : 0 <= fl <= 5) by lia.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Dp6_pathiGU.defl_pathGU_intro sa (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.DInstance.dcall (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.ds_strm sa) inp room) fl DDs ZCWF PAT HFL HIL HAO) as PATH0.
  pose proof DSZ as (SZw & SZh & SZl).
  assert (PATH : defl_pathGU (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gWS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gHS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gLB t) (map (fun v => v mod 256) inp) fl
                   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.Deflate.deflate_core (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2D6.Dp6_witGU.dc_stateW sa inp room) fl) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2D6.Dp6_witGU.dc_stateW sa inp room)).
  { rewrite <- SZw, <- SZh, <- SZl. exact PATH0. }
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DJunk6G.dinvq6G_core sa (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.DInstance.dcall (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.ds_strm sa) inp room) fl DINV ZCWF HFL) as CORE.
  cbv zeta in CORE. destruct CORE as (DINV1 & NI1 & AI1 & OUT1 & AO1 & RC1).
  set (rest0 := map (fun x => Z_to_bv 8 x) old) in *.
  assert (LR0 : Z.of_nat (length rest0) = room) by (unfold rest0; rewrite length_map; exact LOLD).
  assert (DIN0' : din m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2D6.Dp6_witGU.dl_ioW L P Q) (map (fun v => v mod 256) inp)) by (rewrite EINP; exact DIN0).
  destruct Yb as (YbI & YbR & Yb0 & YbL & YbG). destruct Yh as (YhI & YhR & Yh0 & YhL & YhG).
  destruct Yp as (YpI & YpR & Yp0 & YpL & YpG). destruct Yw as (YwI & YwR & Yw0 & YwL & YwG).
  destruct Ys as (YsI & YsR & Ys0 & YsL & YsG).
  destruct RRB as (RRB0 & RRBL & RRBG).
  assert (LO' : lo <= lo' /\ lo' = bv_unsigned sp - 4096) by (subst lo'; split; [exact LOSP| rewrite DCSTK; reflexivity]).
  assert (PST' : P + rlen inp <= lo') by (subst lo'; exact PSTK).
  assert (BEL : dlay_belowG (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2D6.Dp6_witGU.dl_ioW L P Q) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gWS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gHS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gLB t) lo' (bv_unsigned sp)).
  { unfold dlay_belowG, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2D6.Dp6_witGU.dl_ioW. cbn [dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab].
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Layout.GLOBALS_TOP in LOG.
    clear - LO' LOG YbL YhL YpL YwL YsL SPS. lia. }
  assert (IO : dio_sepG (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2D6.Dp6_witGU.dl_ioW L P Q) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gWS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gHS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gLB t)
                 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.ZIface.zlength (map (fun v => v mod 256) inp)) (Z.of_nat (length rest0)) lo').
  { rewrite EINP, LR0. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.ZIface.zlength. fold (rlen inp).
    pose proof (Zle_0_nat (length inp)) as RIN0. fold (rlen inp) in RIN0.
    constructor; cbn [dl_NI dl_NO dl_As dl_Aw dl_Ap dl_Ah dl_Ab OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2D6.Dp6_witGU.dl_ioW]; unfold apart.
    - clear - IP0 PST' RIN0. lia.
    - clear - RRB0 RRBL PQ1 PQ2 LO' RM0. lia.
    - clear - RIMG PQ1 PQ2 RM0. lia.
    - clear - SIR PQ1 PQ2 RM0 RIN0. lia.
    - clear - YsI RIN0. lia.
    - clear - YwI RIN0. lia.
    - clear - YpI RIN0. lia.
    - clear - YhI RIN0. lia.
    - clear - YbI RIN0. lia.
    - clear - YsR PQ1 PQ2 RM0. lia.
    - clear - YwR PQ1 PQ2 RM0. lia.
    - clear - YpR PQ1 PQ2 RM0. lia.
    - clear - YhR PQ1 PQ2 RM0. lia.
    - clear - YbR PQ1 PQ2 RM0. lia. }
  assert (ROOM' : (length (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.cs_out_rev (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.ds_strm (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.Deflate.deflate_core (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2D6.Dp6_witGU.dc_stateW sa inp room) fl)))) <= length rest0)%nat).
  { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2D6.Dp6_witGU.dc_stateW, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.DInstance.call_strm. change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.ZIface.zc_avail_out (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.DInstance.dcall (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.ds_strm sa) inp room)) with room in OUT1.
    clear - OUT1 AO1 LR0. lia. }
  pose proof (HTOP (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2D6.Dp6_witGU.dl_ioW L P Q) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gWS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gHS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gLB t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2D6.Dp6_witGU.dc_stateW sa inp room) fl
                (map (fun v => v mod 256) inp) rest0 lo'
                ra sp gp tp t0 t1 t2 s0 s1 (wz (dl_S L)) (wz fl) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                DREP0 DSZ0 DIN0' DOUT0 MI RC STKb
                ltac:(clear - LO'; destruct LO' as [_ E]; rewrite E; unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK; lia)
                SP16 BEL IO HFL PATH ROOM' eq_refl eq_refl) as D6.
  (* the model: RT's call is S5's (dm0_call_all), and the totals move by what it takes and writes *)
  assert (TINt : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepU.RDf.zs_totalin (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepU.RDf.d_strm t) + Z.of_nat (length inp) < 2 ^ 64).
  { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.rzc_spec in TIN64. cbn [zc_dtin snd] in TIN64. unfold rt_dtin, rlen in TIN64.
    rewrite ETIt in TIN64 |- *. rewrite Z.mod_small in TIN64 by exact ZT1. exact TIN64. }
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DRebase64.dm0w_call64 sa t inp room fl DM0 BYTF ltac:(unfold rlen in DIN31; exact DIN31) RM0 TINt (m2f_ofG fl HFL))
    as (tq & ERT & DM01).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DRebase64.dm0w_call_tot64 sa t inp room fl _ _ _ _ DM0 BYTF
                ltac:(unfold rlen in DIN31; exact DIN31) RM0 TINt (m2f_ofG fl HFL) ERT) as (TT1 & TO1).
  assert (EPROG : zc_dcall z (Some (b0, b1, b2, b3, b4), t) inp room fl
                  = mret (snd (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DCallRT.dc_res sa inp room fl), (Some (b0, b1, b2, b3, b4), tq),
                          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.cs_next_in (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.ds_strm (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DCallRT.dc_res sa inp room fl))),
                          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.cs_output (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.ds_strm (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DCallRT.dc_res sa inp room fl))))).
  { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.rzc_spec. cbn [zc_dcall fst snd]. rewrite ERT. reflexivity. }
  rewrite EPROG.
  apply implM_ret.
  eapply evt_mono; [exact D6|].
  intros ms' POST.
  destruct POST as (u0 & u1 & u2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & u3 & u4 & u5 & u6 & m' & -> & MU & WM & MI' & STK'
                    & DREP' & DSZ' & DIN' & DOUT').
  change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DCallRT.dc_res sa inp room fl) with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.Deflate.deflate_core (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2D6.Dp6_witGU.dc_stateW sa inp room) fl) in DM01, TT1, TO1 |- *.
  set (sF := fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.Deflate.deflate_core (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2D6.Dp6_witGU.dc_stateW sa inp room) fl)) in *.
  set (rcF := snd (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.Deflate.deflate_core (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2D6.Dp6_witGU.dc_stateW sa inp room) fl)) in *.
  cbn [dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab dl_NO OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2D6.Dp6_witGU.dl_ioW] in MU.
  (* S5's facts at the call, restated at sF *)
  assert (NI1' : 0 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.cs_next_in (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.ds_strm sF) <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.ZIface.zlength (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.ZIface.zc_input (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.DInstance.dcall (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.ds_strm sa) inp room)))
    by exact NI1.
  assert (AI1' : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.cs_next_in (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.ds_strm sF) + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.ds_strm sF)
                 = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.ZIface.zlength (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.ZIface.zc_input (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.DInstance.dcall (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.ds_strm sa) inp room))) by exact AI1.
  assert (OUT1' : Z.of_nat (length (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.cs_out_rev (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.ds_strm sF))) + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.cs_avail_out (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.ds_strm sF) = room) by exact OUT1.
  assert (AO1' : 0 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.cs_avail_out (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.ds_strm sF)) by exact AO1.
  assert (RC1' : - 2 ^ 31 <= rcF < 2 ^ 31) by exact RC1.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.DInstance.dcall, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.ZIface.zlength in NI1', AI1'. cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.ZIface.zc_input] in NI1', AI1'. rewrite length_map in NI1', AI1'.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DJunk6G.deflate_core_dinv6G sa (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.DInstance.dcall (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.ds_strm sa) inp room) fl (proj1 DINV) ZCWF HFL) as (_ & _ & DP).
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateSafe.dpost_ok in DP. cbv zeta in DP. destruct DP as (_ & _ & _ & _ & _ & _ & _ & FBo & _).
  assert (FB : Forall (fun x => 0 <= x < 256) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.cs_output (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.ds_strm sF))) by exact FBo.
  assert (LOUT : length (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.cs_output (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.ds_strm sF)) = length (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.cs_out_rev (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.ds_strm sF))).
  { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.cs_output. rewrite <- rev_alt. apply length_rev. }
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DRebaseStmt.dm0w_totalin sF tq DM01) as ETIq. destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DRebaseFaces.dm0w_tout sF tq DM01) as (ETOwq & TOnnq).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.Dinv6G.dinvq6G_zok sF (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DRebaseFaces.dm0w_inv sF tq DM01)) as (ZQ1 & ZQ2 & _).
  cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.ZIface.zs_total_in OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.ZIface.zs_total_out OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.zstrm_of_cs] in ZQ1, ZQ2.
  assert (SB : dl_S L + 112 <= rc_b c).
  { destruct CLI as [(C1 & C2)|[(bs & Hbs & BS1 & BS2)|(N112 & _ & _)]]; [exact C2| |discriminate N112].
    pose proof (RBR bs ltac:(apply in_or_app; right; apply in_or_app; right; exact Hbs)) as (_ & BSL & _).
    clear - BSL BS1 BS2 LOSPe SPB SPS. lia. }
  (* the stack below D6's floor is untouched; the whole frame is the caller's again *)
  assert (STKa' : stk usegs m' lo lo').
  { apply (stk_transport_disjoint usegs _ m m' lo lo' STKa MU WM).
    cbn [disjoint_from]. clear - LO' SPS LOSPe YsL YwL YpL YhL YbL RRBL PQ1 PQ2 LR0 RM0. repeat split; lia. }
  assert (STK'' : stk usegs m' lo (bv_unsigned sp)).
  { apply (stk_merge usegs m' lo lo' (bv_unsigned sp) STKa' STK'). clear - LO'. lia. }
  assert (ENV2 : ZLI.lx_env m' s (zd_blocksG (dbp (b0, b1, b2, b3, b4)) L (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gWS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gHS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gLB t))
                   (map rblk (O1 ++ (pq, kq) :: O2) ++ rc_lb c) sp tp (rc_b c) lo errv (rc_canary c)).
  { apply (lx_env_munch _ m m' s _ _ sp sp tp (rc_b c) lo errv (rc_canary c) RHEAP_frame_proof ENV' MU WM MI' STK'' SPB).
    - unfold zd_blocksG, dbp.
      repeat apply Forall_cons; try apply Forall_nil; unfold rclient_write_ok; cbn [fst snd].
      + left. clear - LO' LOC. lia.
      + left. clear - LO' LOC SPS LOSPe. lia.
      + right. right. exists (fst b0, dl_As L, 5968). split; [apply in_or_app; left; do 4 right; left; reflexivity|].
        cbn [blk_addr blk_size fst snd]. split; lia.
      + right. right. exists (fst b1, dl_Aw L, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gWS t * 2). split; [apply in_or_app; left; do 3 right; left; reflexivity|].
        cbn [blk_addr blk_size fst snd]. split; lia.
      + right. right. exists (fst b2, dl_Ap L, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gWS t * 2). split; [apply in_or_app; left; do 2 right; left; reflexivity|].
        cbn [blk_addr blk_size fst snd]. split; lia.
      + right. right. exists (fst b3, dl_Ah L, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gHS t * 2). split; [apply in_or_app; left; right; left; reflexivity|].
        cbn [blk_addr blk_size fst snd]. split; lia.
      + right. right. exists (fst b4, dl_Ab L, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gLB t * 4). split; [apply in_or_app; left; left; reflexivity|].
        cbn [blk_addr blk_size fst snd]. split; lia.
      + right. right. exists (rblk (pq, kq)). split; [apply in_or_app; right; apply in_or_app; left; exact INR|].
        unfold rblk. cbn [blk_addr blk_size fst snd]. clear - PQ1 PQ2 LR0. lia.
    - intros a Ha. cbn [outside].
      clear - Ha SPB SB LO' LOSPe LOG SPS YsL YwL YpL YhL YbL YsG YwG YpG YhG YbG RRBL RRBG PQ1 PQ2 LR0 RM0.
      unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Layout.GLOBALS_TOP in LOG. repeat split; lia. }
  unfold gz_post.
  exists u0, u1, u2, (wz (rcF mod 2 ^ 64)), c1, c2, c3, c4, c5, c6, c7, u3, u4, u5, u6, F, fc, m'.
  split; [reflexivity|]. split; [exact FRM|].
  (* the size link at the new pair, and the RT geometry is the call's *)
  pose proof (dm0w_dszW sF tq DM01) as DSZq.
  assert (EG : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gWS tq = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gWS t /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gHS tq = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gHS t /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gLB tq = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gLB t).
  { destruct DSZq as (Q1 & Q2 & Q3). destruct DSZ' as (R1 & R2 & R3). clear - Q1 Q2 Q3 R1 R2 R3. split; [lia| split; lia]. }
  split.
  { (* the env: zlib's blocks back as dsownG at the new state's geometry (the same sizes) *)
    cbn [fst snd]. split; [| exact LOSPe]. exists errv. destruct ENV2 as (HP2 & REST2). split; [| exact REST2].
    eapply RHEAP_perm; [exact HP2|]. apply Permutation_sym. rewrite (map_app rblk (O1 ++ (pq, kq) :: O2)).
    apply perm_mid. destruct EG as (G1 & G2 & G3). rewrite <- G1, <- G2, <- G3. apply dsownRG_perm. exact DB. }
  split.
  { (* the frame: what D6 wrote outside the stream is zlib's or the room, never the caller's *)
    unfold rt_frame. split; [| split; reflexivity].
    apply (lx_pres_of_munch (rc_lb c) (bv_unsigned sp) _ _ m m' MU WM).
    intros a (NX & HC). cbn [rin_ivs fst snd] in NX. cbn [outside].
    destruct HC as [HA|[(bc & Hbc & HB1 & HB2)|(HS1 & HS2)]].
    - clear - HA NX LO' LOSPe YsL YwL YpL YhL YbL RRBL PQ1 PQ2 LR0 RM0. repeat split; lia.
    - assert (Hbc' : In bc (map rblk (O1 ++ (pq, kq) :: O2) ++ rc_lb c)) by (apply in_or_app; right; exact Hbc).
      pose proof (RBR bc (in_or_app _ _ _ (or_intror Hbc'))) as (BC0 & BCL & _).
      pose proof (heap_sep _ _ _ _ (rblk (pq, kq)) bc RHEAP_blocks_nodup_proof RHEAP_blocks_disjoint_proof HPa
                    ltac:(apply in_or_app; right; exact INR) Hbc) as XR.
      unfold zd_blocksG, dbp in HP.
      pose proof (heap_sep _ _ _ _ _ bc RHEAP_blocks_nodup_proof RHEAP_blocks_disjoint_proof HP ltac:(left; reflexivity) Hbc') as Xb.
      pose proof (heap_sep _ _ _ _ _ bc RHEAP_blocks_nodup_proof RHEAP_blocks_disjoint_proof HP ltac:(right; left; reflexivity) Hbc') as Xh.
      pose proof (heap_sep _ _ _ _ _ bc RHEAP_blocks_nodup_proof RHEAP_blocks_disjoint_proof HP ltac:(do 2 right; left; reflexivity) Hbc') as Xp.
      pose proof (heap_sep _ _ _ _ _ bc RHEAP_blocks_nodup_proof RHEAP_blocks_disjoint_proof HP ltac:(do 3 right; left; reflexivity) Hbc') as Xw.
      pose proof (heap_sep _ _ _ _ _ bc RHEAP_blocks_nodup_proof RHEAP_blocks_disjoint_proof HP ltac:(do 4 right; left; reflexivity) Hbc') as Xs.
      unfold rblk, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.gaddr in XR. cbn [blk_addr blk_size fst snd] in XR, Xb, Xh, Xp, Xw, Xs.
      clear - HB1 HB2 NX BC0 BCL XR Xb Xh Xp Xw Xs LO' LOSPe SPS PQ1 PQ2 LR0 RM0. repeat split; lia.
    - clear - HS1 NX LO' LOSPe LOG SPS YsL YwL YpL YhL YbL YsG YwG YpG YhG YbG RRBL RRBG PQ1 PQ2 LR0 RM0.
      unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Layout.GLOBALS_TOP in LOG. repeat split; lia. }
  split.
  { (* the other owned blocks are kept *)
    unfold keeps. intros xw Hx.
    pose proof (bv_unsigned_in_range 64 xw) as RX. unfold bv_modulus in RX. cbn in RX.
    split; [| apply WM].
    apply MU.
    destruct (fp_in (O1 ++ O2) (bv_unsigned xw) Hx) as (q & Hq & Hr). destruct q as [[qb qa] qn].
    assert (HqL : In (rblk ((qb, qa), qn)) (map rblk (O1 ++ (pq, kq) :: O2) ++ rc_lb c)) by (apply lb_other; exact Hq).
    assert (HqA : In (rblk ((qb, qa), qn)) (zd_blocksG (dbp (b0, b1, b2, b3, b4)) L (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gWS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gHS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gLB t)
                                            ++ map rblk (O1 ++ O2) ++ rc_lb c))
      by (apply in_or_app; right; apply in_or_app; left; apply in_map; exact Hq).
    pose proof (room_apart s m (zd_blocksG (dbp (b0, b1, b2, b3, b4)) L (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gWS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gHS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gLB t)) (rc_lb c)
                  O1 O2 pq kq _ HP HqA) as XR.
    pose proof (RBR _ (in_or_app _ _ _ (or_intror HqL))) as (QB0 & QBL & _).
    unfold zd_blocksG, dbp in HP.
    pose proof (heap_sep _ _ _ _ _ _ RHEAP_blocks_nodup_proof RHEAP_blocks_disjoint_proof HP ltac:(left; reflexivity) HqL) as Xb.
    pose proof (heap_sep _ _ _ _ _ _ RHEAP_blocks_nodup_proof RHEAP_blocks_disjoint_proof HP ltac:(right; left; reflexivity) HqL) as Xh.
    pose proof (heap_sep _ _ _ _ _ _ RHEAP_blocks_nodup_proof RHEAP_blocks_disjoint_proof HP ltac:(do 2 right; left; reflexivity) HqL) as Xp.
    pose proof (heap_sep _ _ _ _ _ _ RHEAP_blocks_nodup_proof RHEAP_blocks_disjoint_proof HP ltac:(do 3 right; left; reflexivity) HqL) as Xw.
    pose proof (heap_sep _ _ _ _ _ _ RHEAP_blocks_nodup_proof RHEAP_blocks_disjoint_proof HP ltac:(do 4 right; left; reflexivity) HqL) as Xs.
    unfold rblk, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.gaddr in XR, QB0, QBL, Xb, Xh, Xp, Xw, Xs, Hr. cbn [blk_addr blk_size fst snd] in XR, QB0, QBL, Xb, Xh, Xp, Xw, Xs, Hr.
    cbn [outside].
    clear - Hr XR QB0 QBL Xb Xh Xp Xw Xs LO' LOSPe SPS PQ1 PQ2 LR0 RM0. repeat split; lia. }
  (* the answer: D6's stream back as the private part and its public bytes, the totals by the model's call *)
  destruct DREP' as ((q1 & q2 & q3 & qr & ZS) & ST').
  pose proof (rw_cells_forget _ _ _ _ ZS) as (j & J).
  unfold zs_call_cells in ZS. apply Malloc_ifaceP.rw_cells_app in ZS. destruct ZS as (ZP' & ZQ').
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2D6.Dp6_witGU.dl_ioW in ZP', ZQ'. cbn [dl_S dl_NI dl_NO dl_As] in ZP', ZQ'.
  assert (DRQ' : DREPqG m' L sF (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.zstrm_of_cs (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.ds_strm sF))).
  { split; [exists q3, qr; unfold zs_priv_cells in ZQ' |- *; exact ZQ'| exact (DSTG_io_backW m' L sF P Q ST')]. }
  assert (DC' : dlay_ceilG L (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gWS tq) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gHS tq) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.gLB tq)).
  { destruct EG as (G1 & G2 & G3). rewrite G1, G2, G3. exact DC. }
  assert (EDTq : zc_dtin z (Some (b0, b1, b2, b3, b4), tq) = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.cs_total_in (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.ds_strm sF)).
  { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.rzc_spec. cbn [zc_dtin snd]. unfold rt_dtin. rewrite ETIq. apply Z.mod_small. exact ZQ1. }
  assert (EDOq : zc_dtout z (Some (b0, b1, b2, b3, b4), tq) = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.cs_total_out (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.ds_strm sF)).
  { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.rzc_spec. cbn [zc_dtout snd]. unfold rt_dtout. symmetry. exact ETOwq. }
  split; [reflexivity|].
  split; [exact RC1'|].
  split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepGU.dsrG_intro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.gptr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.gaddr (b0, b1, b2, b3, b4) L sF tq m' DB DRQ' DC' DSZq DM01)|].
  split.
  { rewrite EDTq, ETI. rewrite Z.mod_small.
    - rewrite <- ETIq, <- ETIt. exact TT1.
    - rewrite ETI in TIN64. unfold rlen in TIN64. clear - ZT1 NI1' TIN64. lia. }
  split.
  { rewrite EDOq, ETO, ETOwq, TO1, ETOw. unfold rlen, Chunk.zlen. rewrite Z.add_mod_idemp_l by lia. reflexivity. }
  split.
  { exists q1, q2.
    assert (EAI : rlen inp - OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.cs_next_in (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.ds_strm sF) = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.ds_strm sF))
      by (unfold rlen; clear - AI1'; lia).
    assert (EAO : room - rlen (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.cs_output (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.ds_strm sF)) = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.cs_avail_out (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.ds_strm sF))
      by (unfold rlen; rewrite LOUT; clear - OUT1'; lia).
    assert (ENO : Q + rlen (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.cs_output (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.ds_strm sF)) = Q + Z.of_nat (length (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.cs_out_rev (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.ds_strm sF))))
      by (unfold rlen; rewrite LOUT; reflexivity).
    rewrite EAI, EAO, ENO, EDTq, EDOq. unfold zs_pub. exact ZP'. }
  split.
  { unfold dout, outv, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2D6.Dp6_witGU.dl_ioW in DOUT'. cbn [dl_NO] in DOUT'. unfold u8arr in DOUT'. destruct DOUT' as (BO & _).
    apply bytes_at_app in BO. destruct BO as (BO & _).
    unfold zbytesU, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.cs_output. rewrite <- rev_alt. exact BO. }
  split; [exact FB|].
  split; [unfold rlen; exact NI1'|].
  split; [unfold rlen; rewrite LOUT; clear - OUT1' AO1'; lia|].
  split; [exists j; exact J|].
  (* (R'): the room's block stays writable: the pre's, carried by the walk's wmono *)
  exact (wr_at_transport _ _ _ _ _ WPQ WM).
Qed.

End DcG.
