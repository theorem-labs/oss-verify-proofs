(*            (shared C5               , rules                ):                           ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                              1 border Require(s) re-pointed at the twin's D17b/ texts, 29 line(s) changed; nothing else differs *)
(* b2 (                ), seat of             ,             the both image's edition of                  (ASan text md5         , first 8), made by                           with the rules                               A COMPOSITION, no machine step of its own. What differs from the ASan text, all read off the LAID                      (      's: adcA_ok, adcA_ok0, adcA_okS): (1) ok_tailC's frame premise has ELEVEN cells with the both contents (slot 0 the shadow of NS + 5896, 8 NS + 5896, 16 the shadow of NS + 132, 24 the shadow of NS + 80, 32 NS + 132, 40 NS + 80, 48 pv, 56 the shadow of NS + 120, 64 NS + 120, 72 S, 80 pd; NS = A0 + 32; the ASan text: thirteen cells, the first one junk j0, which stays a quantified list as in the laid adcA_ok0); (2) ok_tailC's entry register file is the both adcA_ok's: sp - 192, s2 = pv + 72, s3 = pv + 80, s4 = the shadow of NS + 96, s5 = NS + 5888, s6 = NS + 112, s7 = the shadow of pv + 80, s8 = pv + 64, s9 = the shadow of pv + 72, s10 = NS + 96, s11 = the shadow of NS + 112; (3) adcA_okS's FOUR 2-alignment conjuncts are PROVED inside, NO new premise: the two grants from the heap's block facts MP0 / MH0 (ZdEndA2.ablk3_factsA, as the 8-alignment two lines above takes them), the source's prev and head from the twin's P16 / H16; (4) numbers: the frame 192 (the ASan text: 208), the image range         ; (5) the Requires and whole paths point at the Both texts (          ,                 , E1, DU and the image-free DslSpec texts stay). It stands on EDITION 2 of                      (midC at sp - 192). Other comments are the ASan text's. *)
(*         (ASan arm 12's DCOPY, layer C, r0           ): THE SUCCESS TAIL. At pending_buf's zalloc return with all
   five grants made (the five blocks first in the heap list, their ids first in the table): the replay is done;
          's A_dcStmt.adcA_ok, then the copy's representation by layer D (A_dcRepA.copy_srep_atA over the source's
   twin at the final memory, copy_srep_defA) and A_copyCS.copy_postA's Some branch (unit-d's ZdCopyU success tail;
               's ZdInitOkA3.ok_tailA shape).
   zlib 1.4 (                 , rewritten on the 1.4 walk A_dcStmt.adcA_ok): the piece now also copies the z_stream
   to dest and sets dest->state / NS->strm (1.3.1 did both before the first zalloc), and it copies each buffer only
   as far as the source uses it. So this text
   - takes the source's five runs at the ENTRY memory (A_dcKit2C.subrun_ofC from the twin's dsk_wrA) and carries
     them to the piece's entry and exit memories by the invariant's keep (A_dcKit2C.cbrun_keepC);
   - gives the walk's premises of each run from the whole buffers' heap facts (A_dcKit2C.run_ofC / runM_ofC) and its
     apartness premises from the heap's block disjointness (new against new: ZdHeapKitA.all_apart_blocksA; new
     against the caller's: AI_blocks_disjoint), narrowed to the runs by A_dcKit2C.adcA_far_subC;
   - the model's result is A_dcRun14A.dc_res14's copy (the model's oracles); memory holds A_dcBlit2A.dcpy14A of the
     twin over the granted bytes' oracles.
   Three rows are Section hypotheses until they exist at 1.4 (           ): the copy's DEQ, RDI and PH rows
   (A_dcRepA's DEQ_DC14_rowA / RDI_DC14_rowA / PH_DEQ_rowA; the rows' seven ranges of the model state come from the
   twin's here, through dcoreq: RDS). No range is asked of the twin's slid: the walk tests its low 32 bits, as
   Api14          does (                 ). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState Deflate Api14.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DS6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_copyCS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A12_keepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_u32. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepLawsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiInitCellA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdInitModelU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepLawsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdEndA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdHeapKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitLibA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dcStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dcRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dcMidC. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dcOpenC. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dcBlit2A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dcRun14A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dcKit2C.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd Require Import A_dcCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dcKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dcKitC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*           speed (     step 3, text-local     ), as the ASan twin *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
(* the fleet's tuned lia: prunes the context to the goal's variables first *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import LiaTuning.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ZA0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.hka_za OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.HKA_FA).
#[local] Abbreviation ZF0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.hka_zf OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.HKA_FA).
#[local] Abbreviation bor := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiInitCellA.bor.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation BITx d := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.aef_bit (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_sched32 d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.sched_ext (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg d))).
(** the five grants' table entries, newest first, and their heap blocks *)
Local Notation NB5c n WS HS LBS pB pH pP pW p0 :=
  [(Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 n), (pB, 32 + LBS * 4)); (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 n), (pH, 32 + HS * 2));
   (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 n), (pP, 32 + WS * 2)); (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 n), (pW, 32 + WS * 2));
   (Z.to_N n, (p0, 32 + 1 * 5968))].
Local Notation NL5c WS HS LBS pB pH pP pW p0 AB AH AP AW A0 :=
  [(pB, AB, 32 + LBS * 4); (pH, AH, 32 + HS * 2); (pP, AP, 32 + WS * 2); (pW, AW, 32 + WS * 2);
   (p0, A0, 32 + 1 * 5968)].
(** the copy's state over three oracles (window, prev, pending_buf) *)
Local Notation DCPY s n gw gp gb :=
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcBlit2A.dcpy14A s (Z.to_N n) (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 n)) (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 n))
     (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 n)) (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 n)) gw gp gb).

(** the zsrepA of a stream at a memory that agrees on its 112 bytes and keeps them writable *)
Lemma zsrepA_keepC : forall (mok : Z -> Z -> Prop) za zf (m m' : mem) pv S z,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.zsrepA mok za zf m pv S z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepLawsA.agree_on m m' pv (pv + 112) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.zsrepA mok za zf m' pv S z.
Proof.
  intros mok za zf m m' pv S z ZS AG.
  destruct ZS as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & (ma & Ema & C9) & (ni & ai & no & ao & rs & D1 & D2 & D3 & D4 & D5)
                  & R1 & R2 & R3 & R4 & PV0 & PV8 & PVH).
  assert (T : forall off cs, rw_cells psegs m (pv + off) cs -> 0 <= off -> off + Z.of_nat (cells_size cs) <= 112 ->
                 rw_cells psegs m' (pv + off) cs).
  { intros off cs H O1 O2. eapply ZiRepLawsA.rw_cells_keepK; [exact H|]. eapply ZiRepLawsA.agree_on_sub; [exact AG| lia| lia]. }
  unfold ZRepA.zsrepA.
  split; [apply T; [exact C1| lia| cbn; lia]|]. split; [apply T; [exact C2| lia| cbn; lia]|].
  split; [apply T; [exact C3| lia| cbn; lia]|]. split; [apply T; [exact C4| lia| cbn; lia]|].
  split; [apply T; [exact C5| lia| cbn; lia]|]. split; [apply T; [exact C6| lia| cbn; lia]|].
  split; [apply T; [exact C7| lia| cbn; lia]|]. split; [apply T; [exact C8| lia| cbn; lia]|].
  split; [exists ma; split; [exact Ema| apply T; [exact C9| lia| cbn; lia]]|].
  split; [exists ni, ai, no, ao, rs; repeat match goal with |- _ /\ _ => split end;
          apply T; first [eassumption | lia | cbn; lia]|].
  repeat split; first [assumption | lia].
Qed.

(** the five ids of the grants, distinct *)
Lemma nodup5C : forall n, 0 <= n -> n + 5 < 2^31 ->
  List.NoDup [Z.to_N (n + 4); Z.to_N (n + 3); Z.to_N (n + 2); Z.to_N (n + 1); Z.to_N n].
Proof.
  intros n N0 N1.
  repeat (apply NoDup_cons; [cbn [In]; intros X; repeat (destruct X as [X|X]; [apply Z2N.inj in X; lia|]); exact X|]).
  apply NoDup_nil.
Qed.

(** stores above the image miss          's cells *)
Lemma aef_disj_aboveC : forall W, Forall (fun iv => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= fst iv) W ->
  forall X n, (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_BLOCK <= X /\ X + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_BLOCK + 24) \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_EXT <= X /\ X + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_EXT + 4096) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.disjoint_from W X n.
Proof.
  intros W FW X n HX. unfold PAEF_BLOCK, PAEF_EXT in HX.
  induction FW as [|[l h] W' Hl FW' IH]; cbn [disjoint_from]; [exact I|].
  split; [| exact IH]. cbn [fst] in Hl. lia.
Qed.

(** a fact out of lia's sight (a disjunction lia would split) *)
Local Ltac hd H := let T := type of H in change (id T) in H.
(** a membership in a literal list, by its first equal entry *)
Local Ltac inl_tac := cbn [In]; repeat (first [left; reflexivity| right]).

Section OkTail.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  #[local] Abbreviation RP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.replayD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD (T:=OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt) (H:=OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj)).
  Hypothesis OKH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_ok.
  (** zlib 1.4: the copy's three rows, held until they exist (A_dcRepA: ZdCopyClosedU's rows word for word, with the
      PH premise and DREL_dcpy14's seven ranges) *)
  Hypothesis DEQ_DC14 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcRepA.DEQ_DC14_rowA.
  Hypothesis RDI_DC14 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcRepA.RDI_DC14_rowA.
  Hypothesis PH_DEQ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcRepA.PH_DEQ_rowA.

  Theorem ok_tailC : forall (L : alayout) (RNG0 RNG5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (ps0 ps5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (LB LBL : list ablk3)
      (FK : list ablock) (m m5 : mem) (HA : Z -> option Z) (z : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm) (ds dt : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (S : Z)
      (p : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.ds_ptrs) (gh : Z)
      (b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 z0 z1 wsrc psrc hsrc bsrc pdj j0 : list byte)
      (ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32)
      (lo sp pv pd : Z) (p0 pW pP pH pB : aptrA) (A0 AW AP AH AB : Z) (bW bP bH bB : list byte) (bz : ablk3)
      (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    (* the model: five grants *)
    BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d) = false -> BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)) = false ->
    BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)) = false -> BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)) = false ->
    BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)) = false ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d + 5 < 2^31 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ids_ok (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lbl_relA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL ->
    AHEAPa L RNG0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m ps0) (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LB ++ LBL) ++ FK) m ->
    (* the             twin at S / p / gh at the call's entry memory, its cells, where its runs lie *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdDeqU.DEQs ds dt ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA_at_hz ZA0 ZF0 32 m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) HA pv z dt S p gh ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.dsk_ranges4A ds -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.dsk_legalA ds -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.dsk_symA ds -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdRdiDefU.dsk_rdi ds z ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcKitC.srcC m pv S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dc_src dt p S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_slid dt) b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) z0 z1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size dt)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_size dt) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lit_bufsize dt) wsrc psrc hsrc bsrc ->
    Forall (fun iv => (exists k, In k (LB ++ LBL) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr k <= fst iv /\ fst iv + snd iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr k + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size k)
                      /\ (pd + 112 <= fst iv \/ fst iv + snd iv <= pd) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= fst iv)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcKitC.srcC_ivls pv S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dc_src dt p S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_slid dt) b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size dt)
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_size dt) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lit_bufsize dt)) ->
    (* the frame and the call's geometry *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_geo sp lo pv pd ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= lo -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= lo -> lo + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcMidC.DC_STACK_C <= sp -> sp <= al_top L -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG0 lo (al_top L - lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG0 AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    In bz LB -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr bz <= pd -> pd + 112 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr bz + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size bz ->
    (* the state at pending_buf's zalloc return *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcMidC.midC AI L RNG0 RNG5 ps0 ps5 LB LBL FK
      (NL5c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size dt) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_size dt) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lit_bufsize dt) pB pH pP pW p0 AB AH AP AW A0) m m5 sp lo pd ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.aef_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_BLOCK OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_EXT m5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_alloc_n d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d))) ->
    (* BOTH (b2): the eleven slots as the laid Both/DUA/Zd/A_dcStmt.adcA_ok0 states them (0 .. 80) *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_frame sp m5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (A0 + 32 + 5896)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (A0 + 32 + 5896)))
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (A0 + 32 + 132)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (A0 + 32 + 80)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (A0 + 32 + 132)))
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (A0 + 32 + 80))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz pv)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (A0 + 32 + 120))))
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (A0 + 32 + 120))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz S)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz pd))
      ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 pd [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 112 pdj] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 (A0 + 32)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dc_cells (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dc_hd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dc_prv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dc_win (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dc_src dt p S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_slid dt) b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15)
                                        (AW + 32)) (AP + 32)) (AH + 32))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 (AW + 32) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat (2 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size dt)) bW] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 (AP + 32) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat (2 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size dt)) bP] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 (AH + 32) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat (2 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_size dt)) bH] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 (AB + 32) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat (4 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lit_bufsize dt)) bB] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG5
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD (RP []) (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify (fun d0 => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_alloc_n d0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d))))
                                      (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcRun14A.dc_res14 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.G0 (BITx d) ds (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d))))
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_blocks d (NB5c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size dt) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_size dt) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lit_bufsize dt) pB pH pP pW p0
                       ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d)))
      ps5
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_copyCS.copy_postA AI OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.def_blksA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A12_keepA.keep_def12A 5 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcMidC.DC_STACK_C
         ra (wz sp) gp (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG0 d ps0 LB LBL FK HA lo pd z ds m)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (sp - 192)) gp (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) y5 y6 y7 (wz (A0 + 32)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) (wz (AB + 32))
               y11 y12 y13 y14 y15 y16 y17
               (wz (pv + 72)) (wz (pv + 80)) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (A0 + 32 + 96))) (wz (A0 + 32 + 5888))
               (wz (A0 + 32 + 112)) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 80))) (wz (pv + 64))
               (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 72))) (wz (A0 + 32 + 96)) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (A0 + 32 + 112))) y28 y29 y30 y31)
          FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.A_DC_RA_B) fc None m5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros L RNG0 RNG5 d ps0 ps5 LB LBL FK m m5 HA z ds dt S p gh b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
      z0 z1 wsrc psrc hsrc bsrc pdj j0 ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc lo sp pv pd p0 pW pP pH pB
      A0 AW AP AH AB bW bP bH bB bz y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31
      B0 B1 B2 B3 B4 AN0 AN1 IDS LREL HP0 DQ SAt R4 LG SY RD SRC SIV GEO LOA LOH LOS SPT FRM0 FSTK FIMG IZ Z1 Z2
      MID AEF5 FR5 PDJ5 NC5 CW CP CH CB.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI. unfold ATOP_MAX, ATOP_MIN in ALO, AHI.
    unfold A_dcMidC.DC_STACK_C in *.
    destruct (ZdInitLibA.tk_valsA (d_alloc_n d) AN0 AN1) as (TK1 & TK2 & TK3 & TK4 & TK5).
    pose proof SAt as (ZS & PS & S0 & S8 & SH & GZ & SC & ARR & TL & RG & DSZ & DB & WA & PA & HA' & PB & BLK & WR & APT & INV
                       & SHA).
    pose proof DSZ as (DZ1 & DZ2 & DZ3 & DZ4 & DZ5 & DZ6 & DZ7 & DZ8 & DZ9 & DZ10 & DZ11 & DZ12 & DZ13 & DZ14).
    pose proof INV as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8 & I9 & _ & _ & _ & _ & W16 & _ & _ & _ & P16 & _ & _ & _
                       & H16 & _ & _ & _ & B16 & _ & _ & _ & _ & _ & I32 & I33).
    pose proof RG as (_ & RGp & _ & _ & RGs & _).
    pose proof WR as (_ & WRW & WRP & WRH & WRB & WRV).
    pose proof (A_dcOpenC.deq_symC ds dt DQ SY) as (SY1 & SY2).
    pose proof GEO as (GL1 & SP16 & SP47 & GHL & PV0 & PV8 & PVR & PVS & PVI & PD0 & PD8 & PDR & PDS & PDI & PVD & LOI).
    clear S0 SH GZ SC ARR TL DB WA PA HA' PB BLK SHA INV.
    hd PV8. hd PD8. hd S8. hd W16. hd P16. hd H16. hd B16. hd SP16.
    pose proof MID as (HP5 & SO5 & LE5 & MI5 & RT5 & ST5 & SZ5 & SHZ5 & KEEP5).
    hd GEO. hd SAt. hd ZS. hd WR. hd MID.
    assert (P2 : forall k, 3 <= k -> (2 ^ k) mod 8 = 0).
    { intros k K. replace k with (3 + (k - 3)) by lia. rewrite Z.pow_add_r by lia. change (2 ^ 3) with 8.
      rewrite Z.mul_comm. apply Z.mod_mul. lia. }
    assert (WSR : 512 <= ds_w_size dt <= 2 ^ 15 /\ ds_w_size dt mod 8 = 0).
    { rewrite DZ3. split; [split; [change 512 with (2 ^ 9)|]; apply Z.pow_le_mono_r; lia| apply P2; lia]. }
    assert (HSR : 256 <= ds_hash_size dt <= 2 ^ 16 /\ ds_hash_size dt mod 8 = 0).
    { rewrite DZ5. split; [split; [change 256 with (2 ^ 8)|]; apply Z.pow_le_mono_r; lia| apply P2; lia]. }
    assert (LBR : 128 <= ds_lit_bufsize dt <= 2 ^ 15 /\ ds_lit_bufsize dt mod 8 = 0).
    { rewrite DZ8. split; [split; [change 128 with (2 ^ 7)|]; apply Z.pow_le_mono_r; lia| apply P2; lia]. }
    destruct WSR as [WSR WSR8]. destruct HSR as [HSR HSR8]. destruct LBR as [LBR LBR8].
    assert (W8 : (2 * ds_w_size dt) mod 8 = 0) by (clear - WSR8; Z.div_mod_to_equations; lia).
    assert (H8 : (2 * ds_hash_size dt) mod 8 = 0) by (clear - HSR8; Z.div_mod_to_equations; lia).
    assert (LB8 : (4 * ds_lit_bufsize dt) mod 8 = 0) by (clear - LBR8; Z.div_mod_to_equations; lia).
    (* the twin's fields the 1.4 copy reads, in range *)
    assert (HWR : 0 <= ds_high_water dt <= 2 * ds_w_size dt) by (clear - I32 DZ9; lia).
    assert (PER : 0 <= ds_pending_out dt /\ 0 <= ds_pending dt
                  /\ ds_pending_out dt + ds_pending dt <= 4 * ds_lit_bufsize dt) by (clear - I5 I6 RGp DZ14; lia).
    assert (SYR : 0 <= ds_sym_next dt /\ ds_lit_bufsize dt + ds_sym_next dt <= 4 * ds_lit_bufsize dt)
      by (clear - SY1 SY2 DZ14; lia).
    assert (SIR : 0 <= ds_insert dt <= ds_strstart dt /\ ds_strstart dt < 2 ^ 31) by (clear - I33 RGs; lia).
    pose proof (A_dcBlit2A.prev_n_rangeA dt ltac:(clear - WSR; lia)) as PNR.
    destruct PER as (PO0 & PE0 & POE). destruct SYR as (SN0 & SNE). destruct SIR as (INR & SSR).
    (* zlib 1.4: the model state's ranges the copy rows take (DREL_dcpy14's), from the twin's through dcoreq *)
    assert (RDS : A_dcRepA.dc14_rangesA ds).
    { apply (A_dcRepA.dc14_ranges_twinA ds dt DQ). unfold A_dcRepA.dc14_rangesA.
      clear - WSR LBR HWR PO0 POE SNE INR SSR. lia. }
    hd RDS.
    clear DZ1 DZ2 DZ3 DZ4 DZ5 DZ6 DZ7 DZ8 DZ9 DZ14 DSZ P2 WSR8 HSR8 LBR8 I1 I2 I3 I4 I5 I6 I7 I8 I9 I32 I33 RGp RGs
      SY1 SY2.
    hd W8. hd H8. hd LB8.
    set (n := d_alloc_n d) in *.
    set (src := dc_src dt p S (ds_slid dt) b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) in *.
    assert (EPN : A_dcStmt.adc_pn src = Api14.dcopy14_prev_n dt)
      by (unfold src; apply A_dcBlit2A.adc_pn_eqA; [exact INR| exact SSR]).
    (* the source's six runs: their blocks *)
    pose proof SIV as SIV0.
    unfold srcC_ivls in SIV. unfold src in SIV. cbn [c_win c_prv c_hd c_pb dc_src] in SIV.
    apply Forall_cons_iff in SIV as [(KS & APS & IHS) SIV]. apply Forall_cons_iff in SIV as [(KV & APV & IHV) SIV].
    apply Forall_cons_iff in SIV as [(KW & APW & IHW) SIV]. apply Forall_cons_iff in SIV as [(KP & APP & IHP) SIV].
    apply Forall_cons_iff in SIV as [(KH & APH & IHH) SIV]. apply Forall_cons_iff in SIV as [(KB & APB & IHB) _].
    cbn [fst snd] in KS, APS, IHS, KV, APV, IHV, KW, APW, IHW, KP, APP, IHP, KH, APH, IHH, KB, APB, IHB.
    destruct KS as (kS & IkS & kS1 & kS2). destruct KV as (kV & IkV & kV1 & kV2).
    destruct KW as (kW & IkW & kW1 & kW2). destruct KP as (kP & IkP & kP1 & kP2).
    destruct KH as (kH & IkH & kH1 & kH2). destruct KB as (kB & IkB & kB1 & kB2).
    unfold ab3_addr, ab3_size in kS1, kS2, kV1, kV2, kW1, kW2, kP1, kP2, kH1, kH2, kB1, kB2, Z1, Z2.
    (* the disjunctions, out of lia's sight until read *)
    hd PVS. hd PDS. hd PVD. hd APS. hd APV. hd APW. hd APP. hd APH. hd APB.
    (* the heap list at m5 and its blocks *)
    set (NLx := NL5c (ds_w_size dt) (ds_hash_size dt) (ds_lit_bufsize dt) pB pH pP pW p0 AB AH AP AW A0) in *.
    set (LH5 := map to_ablock (NLx ++ LB ++ LBL) ++ FK) in *.
    assert (INN : forall b, In b NLx -> In (to_ablock b) LH5)
      by (intros b Hb; unfold LH5; apply in_or_app; left; apply in_map; apply in_or_app; left; exact Hb).
    assert (INO : forall b, In b (LB ++ LBL) -> In (to_ablock b) LH5)
      by (intros b Hb; unfold LH5; apply in_or_app; left; apply in_map; apply in_or_app; right; exact Hb).
    assert (INL0 : forall b, In b (LB ++ LBL) -> In (to_ablock b) (map to_ablock (LB ++ LBL) ++ FK))
      by (intros b Hb; apply in_or_app; left; apply in_map; exact Hb).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP5) as NDH.
    assert (NDN : List.NoDup (map to_ablock NLx)).
    { unfold LH5 in NDH. apply NoDup_app_remove_r in NDH. rewrite map_app in NDH. apply NoDup_app_remove_r in NDH.
      exact NDH. }
    assert (XNE : forall x y, In x NLx -> In y (LB ++ LBL) -> to_ablock x <> to_ablock y).
    { intros x y Hx Hy E. unfold LH5 in NDH. apply NoDup_app_remove_r in NDH. rewrite map_app in NDH.
      apply (ZdHeapKitA.nodup_app_notinA _ _ (to_ablock x) NDH); [apply in_map; exact Hx| rewrite E; apply in_map; exact Hy]. }
    assert (APX : forall x y P k Q j, In x NLx -> In y (LB ++ LBL) -> ab3_addr x <= P -> P + k <= ab3_addr x + ab3_size x ->
              ab3_addr y <= Q -> Q + j <= ab3_addr y + ab3_size y -> P + k <= Q \/ Q + j <= P).
    { intros x y P k Q j Hx Hy X1 X2 Y1 Y2.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP5
                    (INN x Hx) (INO y Hy) (XNE x y Hx Hy)) as DJ.
      destruct x as [[px Ax] nx], y as [[py Ay] ny]. unfold ab3_addr, ab3_size in *. cbn in DJ, X1, X2, Y1, Y2. lia. }
    (* a new block's payload range against a range of one of the caller's blocks *)
    assert (APN : forall (px : aptrA) Ax nx len y Q j, In (px, Ax, nx) NLx -> 0 <= len -> 32 + len <= nx ->
              In y (LB ++ LBL) -> ab3_addr y <= Q -> Q + j <= ab3_addr y + ab3_size y ->
              Ax + 32 + len <= Q \/ Q + j <= Ax + 32).
    { intros px Ax nx len y Q j Hx L0 L1 Hy Y1 Y2.
      apply (APX (px, Ax, nx) y (Ax + 32) len Q j Hx Hy); [unfold ab3_addr; cbn [fst snd]; lia
                                                           | unfold ab3_addr, ab3_size; cbn [fst snd]; lia
                                                           | exact Y1| exact Y2]. }
    assert (IS0 : In (p0, A0, 32 + 1 * 5968) NLx) by (cbn; tauto).
    assert (IW0 : In (pW, AW, 32 + (ds_w_size dt) * 2) NLx) by (cbn; tauto).
    assert (IP0 : In (pP, AP, 32 + (ds_w_size dt) * 2) NLx) by (cbn; tauto).
    assert (IH0 : In (pH, AH, 32 + (ds_hash_size dt) * 2) NLx) by (cbn; tauto).
    assert (IB0 : In (pB, AB, 32 + (ds_lit_bufsize dt) * 4) NLx) by (cbn; tauto).
    destruct (ZdEndA2.ablk3_factsA AI _ _ _ _ _ _ HP5 (INN _ IS0)) as (KS0 & _ & TS0 & MS0 & _).
    destruct (ZdEndA2.ablk3_factsA AI _ _ _ _ _ _ HP5 (INN _ IW0)) as (KW0 & _ & TW0 & MW0 & _).
    destruct (ZdEndA2.ablk3_factsA AI _ _ _ _ _ _ HP5 (INN _ IP0)) as (KP0 & _ & TP0 & MP0 & _).
    destruct (ZdEndA2.ablk3_factsA AI _ _ _ _ _ _ HP5 (INN _ IH0)) as (KH0 & _ & TH0 & MH0 & _).
    destruct (ZdEndA2.ablk3_factsA AI _ _ _ _ _ _ HP5 (INN _ IB0)) as (KB0 & _ & TB0 & MB0 & _).
    unfold ab3_addr, ab3_size in KS0, TS0, MS0, KW0, TW0, MW0, KP0, TP0, MP0, KH0, TH0, MH0, KB0, TB0, MB0.
    cbn [fst snd] in KS0, TS0, MS0, KW0, TW0, MW0, KP0, TP0, MP0, KH0, TH0, MH0, KB0, TB0, MB0.
    assert (IBK : forall A k, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk A k -> AddrAU.img_hi <= A)
      by (intros A k X; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in X; lia).
    apply IBK in KS0, KW0, KP0, KH0, KB0. clear IBK.
    hd MS0. hd MW0. hd MP0. hd MH0. hd MB0.
    (* the ranges' facts at m5: footprint, memcpy windows, zero shadow *)
    destruct (A_dcMidC.blk_rangeC AI L RNG5 _ _ m5 _ (A0 + 32) 5968 HP5 (INN _ IS0) ltac:(unfold ab3_addr; cbn; clear; lia)
                ltac:(unfold ab3_addr, ab3_size; cbn; clear; lia) ltac:(lia) ltac:(clear - MS0; unfold id in MS0; Z.div_mod_to_equations; lia)
                ltac:(reflexivity)) as (RNS & WNS & ANS & ZNS & INS & TNS & MNS & SNS).   (* 5968 mod 8 = 0 (         , as the ASan twin: lia fails here on r2) *)
    destruct (A_dcMidC.blk_rangeC AI L RNG5 _ _ m5 _ (AW + 32) (2 * (ds_w_size dt)) HP5 (INN _ IW0) ltac:(unfold ab3_addr; cbn; clear; lia)
                ltac:(unfold ab3_addr, ab3_size; cbn; clear; lia) ltac:(lia) ltac:(clear - MW0; unfold id in MW0; Z.div_mod_to_equations; lia)
                W8) as (RNW & WNW & ANW & ZNW & INW & TNW & MNW & _).
    destruct (A_dcMidC.blk_rangeC AI L RNG5 _ _ m5 _ (AP + 32) (2 * (ds_w_size dt)) HP5 (INN _ IP0) ltac:(unfold ab3_addr; cbn; clear; lia)
                ltac:(unfold ab3_addr, ab3_size; cbn; clear; lia) ltac:(lia) ltac:(clear - MP0; unfold id in MP0; Z.div_mod_to_equations; lia)
                W8) as (RNP & WNP & ANP & ZNP & INP & TNP & MNP & _).
    destruct (A_dcMidC.blk_rangeC AI L RNG5 _ _ m5 _ (AH + 32) (2 * (ds_hash_size dt)) HP5 (INN _ IH0) ltac:(unfold ab3_addr; cbn; clear; lia)
                ltac:(unfold ab3_addr, ab3_size; cbn; clear; lia) ltac:(lia) ltac:(clear - MH0; unfold id in MH0; Z.div_mod_to_equations; lia)
                H8) as (RNH & WNH & ANH & ZNH & INH & TNH & MNH & _).
    destruct (A_dcMidC.blk_rangeC AI L RNG5 _ _ m5 _ (AB + 32) (4 * (ds_lit_bufsize dt)) HP5 (INN _ IB0) ltac:(unfold ab3_addr; cbn; clear; lia)
                ltac:(unfold ab3_addr, ab3_size; cbn; clear; lia) ltac:(lia) ltac:(clear - MB0; unfold id in MB0; Z.div_mod_to_equations; lia)
                LB8) as (RNB & WNB & ANB & ZNB & INB & TNB & MNB & _).
    destruct (A_dcMidC.blk_rangeC AI L RNG5 _ _ m5 kS S 5968 HP5 (INO _ IkS) kS1 kS2 ltac:(clear - WSR HSR LBR; lia) S8 ltac:(first [reflexivity | lia]))
      as (RSS & WSS & ASS & ZSS & ISS & TSS & MSS & SSS).
    destruct (A_dcMidC.blk_rangeC AI L RNG5 _ _ m5 kV pv 112 HP5 (INO _ IkV) kV1 kV2 ltac:(clear - WSR HSR LBR; lia) PV8 ltac:(first [reflexivity | lia]))
      as (RSV & WSV & ASV & ZSV & ISV & TSV & _ & SSV).
    destruct (A_dcMidC.blk_rangeC AI L RNG5 _ _ m5 kW (DSLayout.p_window p) (2 * (ds_w_size dt)) HP5 (INO _ IkW) kW1 kW2 ltac:(lia)
                ltac:(clear - W16; unfold id in W16; Z.div_mod_to_equations; lia) W8) as (RSW & WSW & ASW & ZSW & ISW & TSW & MSW & _).
    destruct (A_dcMidC.blk_rangeC AI L RNG5 _ _ m5 kP (DSLayout.p_prev p) (2 * (ds_w_size dt)) HP5 (INO _ IkP) kP1 kP2 ltac:(lia)
                ltac:(clear - P16; unfold id in P16; Z.div_mod_to_equations; lia) W8) as (RSP & WSP & ASP & ZSP & ISP & TSP & MSP & _).
    destruct (A_dcMidC.blk_rangeC AI L RNG5 _ _ m5 kH (DSLayout.p_head p) (2 * (ds_hash_size dt)) HP5 (INO _ IkH) kH1 kH2 ltac:(lia)
                ltac:(clear - H16; unfold id in H16; Z.div_mod_to_equations; lia) H8) as (RSH & WSH & ASH & ZSH & ISH & TSH & MSH & _).
    destruct (A_dcMidC.blk_rangeC AI L RNG5 _ _ m5 kB (DSLayout.p_pending_buf p) (4 * (ds_lit_bufsize dt)) HP5 (INO _ IkB) kB1 kB2
                ltac:(lia) ltac:(clear - B16; unfold id in B16; Z.div_mod_to_equations; lia) LB8)
      as (RSB & WSB & ASB & ZSB & ISB & TSB & MSB & _).
    assert (IZL : In bz (LB ++ LBL)) by (apply in_or_app; left; exact IZ).
    destruct (A_dcMidC.blk_rangeC AI L RNG5 _ _ m5 bz pd 112 HP5 (INO _ IZL) Z1 Z2 ltac:(clear - WSR HSR LBR; lia) PD8 ltac:(first [reflexivity | lia]))
      as (RSD & WSD & ASD & ZSD & ISD & TSD & _ & SSD).
    change (112 / 8) with 14 in SSV, SSD. change (5968 / 8) with 746 in SNS, SSS.
    (* the five new ranges pairwise apart *)
    pose proof NDN as NDR. apply NoDup_rev in NDR. rewrite <- map_rev in NDR.
    pose proof (ZdHeapKitA.all_apart_blocksA AI L RNG5 (psa_m ps5) LH5 m5 (rev NLx)
                  [(A0 + 32, 5968); (AW + 32, 2 * ds_w_size dt); (AP + 32, 2 * (ds_w_size dt));
                   (AH + 32, 2 * ds_hash_size dt); (AB + 32, 4 * ds_lit_bufsize dt)] HP5
                  ltac:(intros b' Hb'; apply INN; apply in_rev; exact Hb') NDR
                  ltac:(cbn [rev app NLx]; repeat apply Forall2_cons; try apply Forall2_nil;
                        unfold ab3_addr, ab3_size; cbn [fst snd]; clear - WSR HSR LBR; lia)) as AA.
    cbn [ZdRepA.all_apartA] in AA. destruct AA as (AAs & AAw & AAp & AAh & _).
    apply Forall_cons_iff in AAs as [N_SW AAs]. apply Forall_cons_iff in AAs as [N_SP AAs].
    apply Forall_cons_iff in AAs as [N_SH AAs]. apply Forall_cons_iff in AAs as [N_SB _].
    apply Forall_cons_iff in AAw as [N_WP AAw]. apply Forall_cons_iff in AAw as [N_WH AAw].
    apply Forall_cons_iff in AAw as [N_WB _].
    apply Forall_cons_iff in AAp as [N_PH AAp]. apply Forall_cons_iff in AAp as [N_PB _].
    apply Forall_cons_iff in AAh as [N_HB _].
    cbn [fst snd] in N_SW, N_SP, N_SH, N_SB, N_WP, N_WH, N_WB, N_PH, N_PB, N_HB.
    hd N_SW. hd N_SP. hd N_SH. hd N_SB. hd N_WP. hd N_WH. hd N_WB. hd N_PH. hd N_PB. hd N_HB.
    (* new ranges apart from the caller's *)
    pose proof (APN _ _ _ 5968 kS S 5968 IS0 ltac:(lia) ltac:(lia) IkS kS1 kS2) as NSS.
    pose proof (APN _ _ _ 5968 kV pv 112 IS0 ltac:(lia) ltac:(lia) IkV kV1 kV2) as NSV.
    pose proof (APN _ _ _ 5968 bz pd 112 IS0 ltac:(lia) ltac:(lia) IZL Z1 Z2) as NSD.
    (*           speed edit (   ), as the ASan twin: each separation hidden as soon as it exists (the last poses' lias split
       on all the earlier ones before; 3.1 s); the hidden set after this block is the original one *)
    hd NSS. hd NSV. hd NSD.
    pose proof (APN _ _ _ (2 * ds_w_size dt) bz pd 112 IW0 ltac:(lia) ltac:(lia) IZL Z1 Z2) as WDp. hd WDp.
    pose proof (APN _ _ _ (2 * ds_w_size dt) bz pd 112 IP0 ltac:(lia) ltac:(lia) IZL Z1 Z2) as PDp. hd PDp.
    pose proof (APN _ _ _ (2 * ds_hash_size dt) bz pd 112 IH0 ltac:(lia) ltac:(lia) IZL Z1 Z2) as HDp. hd HDp.
    pose proof (APN _ _ _ (4 * ds_lit_bufsize dt) bz pd 112 IB0 ltac:(lia) ltac:(lia) IZL Z1 Z2) as BDp. hd BDp.
    pose proof (APN _ _ _ (2 * ds_w_size dt) kS S 5968 IW0 ltac:(lia) ltac:(lia) IkS kS1 kS2) as WSp. hd WSp.
    pose proof (APN _ _ _ (2 * ds_w_size dt) kS S 5968 IP0 ltac:(lia) ltac:(lia) IkS kS1 kS2) as PSp. hd PSp.
    pose proof (APN _ _ _ (2 * ds_hash_size dt) kS S 5968 IH0 ltac:(lia) ltac:(lia) IkS kS1 kS2) as HSp. hd HSp.
    pose proof (APN _ _ _ (4 * ds_lit_bufsize dt) kS S 5968 IB0 ltac:(lia) ltac:(lia) IkS kS1 kS2) as BSp. hd BSp.
    (* each whole source buffer apart from everything the piece writes *)
    assert (FAR0 : forall y Q j, In y (LB ++ LBL) -> ab3_addr y <= Q -> Q + j <= ab3_addr y + ab3_size y ->
              (pd + 112 <= Q \/ Q + j <= pd) ->
              A_dcStmt.adcA_far Q j pd (A0 + 32) (AW + 32) (AP + 32) (AH + 32) (AB + 32) src).
    { intros y Q j Hy Y1 Y2 YD. unfold A_dcStmt.adcA_far, A_dcStmt.DC_SIZE. unfold src. cbn [c_ws c_hs c_lb dc_src].
      split; [exact (A_dcKit2C.ap_flipC _ _ _ _ (APN _ _ _ 5968 y Q j IS0 ltac:(lia) ltac:(lia) Hy Y1 Y2))|].
      split; [exact (A_dcKit2C.ap_flipC _ _ _ _ YD)|].
      split; [exact (A_dcKit2C.ap_flipC _ _ _ _ (APN _ _ _ (2 * ds_w_size dt) y Q j IW0 ltac:(lia) ltac:(lia) Hy Y1 Y2))|].
      split; [exact (A_dcKit2C.ap_flipC _ _ _ _ (APN _ _ _ (2 * ds_w_size dt) y Q j IP0 ltac:(lia) ltac:(lia) Hy Y1 Y2))|].
      split; [exact (A_dcKit2C.ap_flipC _ _ _ _ (APN _ _ _ (2 * ds_hash_size dt) y Q j IH0 ltac:(lia) ltac:(lia) Hy Y1 Y2))|].
      exact (A_dcKit2C.ap_flipC _ _ _ _ (APN _ _ _ (4 * ds_lit_bufsize dt) y Q j IB0 ltac:(lia) ltac:(lia) Hy Y1 Y2)). }
    pose proof (FAR0 kW (DSLayout.p_window p) (2 * ds_w_size dt) IkW kW1 kW2 APW) as FARW.
    pose proof (FAR0 kP (DSLayout.p_prev p) (2 * ds_w_size dt) IkP kP1 kP2 APP) as FARP.
    pose proof (FAR0 kH (DSLayout.p_head p) (2 * ds_hash_size dt) IkH kH1 kH2 APH) as FARH.
    pose proof (FAR0 kB (DSLayout.p_pending_buf p) (4 * ds_lit_bufsize dt) IkB kB1 kB2 APB) as FARB.
    clear FAR0.
    (* the source's cells at m5; its five runs, taken at the entry memory and kept *)
    assert (SRC5 : srcC m5 pv S src z0 z1 (ds_w_size dt) (ds_hash_size dt) (ds_lit_bufsize dt) wsrc psrc hsrc bsrc).
    { eapply (A_dcMidC.srcC_keep AI (map to_ablock (LB ++ LBL) ++ FK) (LB ++ LBL) sp pd m m5); [exact KEEP5| exact INL0
             | exact SRC| lia| lia| lia| exact SIV0]. }
    destruct (srcC_elim _ _ _ _ _ _ _ _ _ _ _ _ _ SRC5) as (SC5 & ZV5 & _ & _ & HS5 & _).
    unfold src in HS5. cbn [c_hd dc_src] in HS5.
    destruct (A_dcKit2C.subrun_ofC m _ _ (DSLayout.p_window p) (ds_high_water dt) WRW ltac:(lia) ltac:(lia)
                ltac:(rewrite DZ10; lia) IHW) as (wsr & RWm).
    destruct (A_dcKit2C.subrun_ofC m _ _ (DSLayout.p_prev p) (2 * Api14.dcopy14_prev_n dt) WRP ltac:(lia) ltac:(lia)
                ltac:(rewrite DZ11; lia) IHP) as (psr & RPm).
    destruct (A_dcKit2C.subrun_ofC m _ _ (DSLayout.p_pending_buf p + ds_pending_out dt) (ds_pending dt) WRB
                ltac:(lia) ltac:(lia) ltac:(rewrite DZ13; lia) IHB) as (bsr & RBm).
    destruct (A_dcKit2C.subrun_ofC m _ _ (DSLayout.p_pending_buf p + ds_lit_bufsize dt) (ds_sym_next dt) WRB
                ltac:(lia) ltac:(lia) ltac:(rewrite DZ13; lia) IHB) as (ysr & RYm).
    pose proof (A_dcKit2C.cbrun_keepC AI _ _ sp pd m m5 _ _ _ kW (DSLayout.p_window p) (2 * ds_w_size dt) KEEP5 INL0 IkW
                  RWm ltac:(lia) kW1 kW2 ltac:(lia) ltac:(lia) APW IHW) as RW5.
    pose proof (A_dcKit2C.cbrun_keepC AI _ _ sp pd m m5 _ _ _ kP (DSLayout.p_prev p) (2 * ds_w_size dt) KEEP5 INL0 IkP
                  RPm ltac:(lia) kP1 kP2 ltac:(lia) ltac:(lia) APP IHP) as RP5.
    pose proof (A_dcKit2C.cbrun_keepC AI _ _ sp pd m m5 _ _ _ kB (DSLayout.p_pending_buf p) (4 * ds_lit_bufsize dt) KEEP5
                  INL0 IkB RBm ltac:(lia) kB1 kB2 ltac:(lia) ltac:(lia) APB IHB) as RB5.
    pose proof (A_dcKit2C.cbrun_keepC AI _ _ sp pd m m5 _ _ _ kB (DSLayout.p_pending_buf p) (4 * ds_lit_bufsize dt) KEEP5
                  INL0 IkB RYm ltac:(lia) kB1 kB2 ltac:(lia) ltac:(lia) APB IHB) as RY5.
    (* the granted bytes' lengths *)
    pose proof (A_dcBlit2A.cb_lenA _ _ _ _ CW) as LJW. pose proof (A_dcBlit2A.cb_lenA _ _ _ _ CP) as LJP.
    pose proof (A_dcBlit2A.cb_lenA _ _ _ _ CH) as LJH. pose proof (A_dcBlit2A.cb_lenA _ _ _ _ CB) as LJB.
    (* ===== the model's result: the copy ===== *)
    cbn [replayD]. apply A_hookF.implMDA_ret_then. apply A_zallocA.implMDA_modify_ret.
    assert (RES : A_dcRun14A.dc_res14 G0 (BITx d) ds n
                  = (Some (DCPY ds n (G0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 n)) (G0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 n)) (G0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 n))),
                     Z_OK)).
    { unfold A_dcRun14A.dc_res14, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.anyd. rewrite B0, B1, B2, B3, B4. reflexivity. }
    rewrite RES.
    (* ===== the walk's premises ===== *)
    assert (SGS : A_dcStmt.adcA_sgeo sp lo pv pd S).
    { unfold A_dcStmt.adcA_sgeo, A_dcStmt.DC_SIZE.
      split; [lia|]. split; [exact S8|]. split; [exact MSS|]. split; [left; lia|]. split; [lia|].
      split; [| clear - APS; unfold id in APS; lia].
      destruct APT as (APV0 & _). apply Forall_cons_iff in APV0 as [X _]. cbn [fst snd] in X.
      unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in X. clear - X. lia. }
    assert (SGN : A_dcStmt.adcA_sgeo sp lo pv pd (A0 + 32)).
    { unfold A_dcStmt.adcA_sgeo, A_dcStmt.DC_SIZE.
      split; [lia|]. split; [clear - MS0; unfold id in MS0; Z.div_mod_to_equations; lia|]. split; [exact MNS|].
      split; [left; lia|]. split; [lia|].
      split; [clear - NSV; unfold id in NSV; lia| clear - NSD; unfold id in NSD; lia]. }
    assert (FP5 : A_dcStmt.adcA_fp RNG5 sp pv pd).
    { unfold A_dcStmt.adcA_fp, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.
      refine (conj (ITreeAU2.rng_fp_le _ _ _ _ LE5 FIMG) (conj _ (conj RSV (conj SSV (conj RSD (conj SSD
               (conj WSV WSD))))))).
      eapply ITreeAU2.rng_fp_le; [exact LE5|]. eapply rng_sub; [exact FSTK| lia| lia]. }
    assert (SFP5 : A_dcStmt.adcA_sfp RNG5 S (A0 + 32))
      by (unfold A_dcStmt.adcA_sfp, A_dcStmt.DC_SIZE; exact (conj RSS (conj SSS (conj RNS (conj SNS (conj WSS WNS)))))).
    assert (OKS : A_dcStmt.adcA_okS RNG5 sp lo pv pd S (A0 + 32) (AW + 32) (AP + 32) (AH + 32) (AB + 32) src).
    { unfold A_dcStmt.adcA_okS. rewrite EPN. unfold src. cbn [c_ws c_hs c_lb c_ss c_ins c_sld c_sn c_hw c_pn c_pb c_po
                                                             c_win c_prv c_hd c_sb dc_src].
      unfold A_dcStmt.DC_SIZE.
      split; [exact GEO|]. split; [exact SGS|]. split; [exact SGN|].
      split; [clear - NSS; unfold id in NSS; lia|].
      split; [exact FP5|]. split; [exact SFP5|].
      split; [repeat split; lia|].
      split; [apply A_dcKit2C.buf_ofC; [exact MNW| exact INW| lia]|].
      split; [apply A_dcKit2C.buf_ofC; [exact MNP| exact INP| lia]|].
      split; [apply A_dcKit2C.buf_ofC; [exact MNH| exact INH| lia]|].
      split; [apply A_dcKit2C.buf_ofC; [exact MNB| exact INB| lia]|].
      split; [eapply (A_dcKit2C.run_ofC RNG5 sp lo (DSLayout.p_window p) (2 * ds_w_size dt) (AW + 32) (2 * ds_w_size dt));
              [exact RSW| exact WSW| exact MSW| exact ISW| lia| exact RNW| exact WNW| lia| lia| lia| lia| lia| lia]|].
      split; [eapply (A_dcKit2C.run_ofC RNG5 sp lo (DSLayout.p_prev p) (2 * ds_w_size dt) (AP + 32) (2 * ds_w_size dt));
              [exact RSP| exact WSP| exact MSP| exact ISP| lia| exact RNP| exact WNP| lia| lia| lia| lia| lia| lia]|].
      split; [eapply (A_dcKit2C.run_ofC RNG5 sp lo (DSLayout.p_head p) (2 * ds_hash_size dt) (AH + 32) (2 * ds_hash_size dt));
              [exact RSH| exact WSH| exact MSH| exact ISH| lia| exact RNH| exact WNH| lia| lia| lia| lia| lia| lia]|].
      split; [eapply (A_dcKit2C.run_ofC RNG5 sp lo (DSLayout.p_pending_buf p) (4 * ds_lit_bufsize dt) (AB + 32)
                        (4 * ds_lit_bufsize dt));
              [exact RSB| exact WSB| exact MSB| exact ISB| lia| exact RNB| exact WNB| lia| lia| lia| lia| lia| lia]|].
      split; [eapply (A_dcKit2C.run_ofC RNG5 sp lo (DSLayout.p_pending_buf p) (4 * ds_lit_bufsize dt) (AB + 32)
                        (4 * ds_lit_bufsize dt));
              [exact RSB| exact WSB| exact MSB| exact ISB| lia| exact RNB| exact WNB| lia| lia| lia| lia| lia| lia]|].
      split.
      { unfold A_dcStmt.adcA_bufap, A_dcStmt.DC_SIZE. cbn [c_ws c_hs c_lb dc_src].
        split; [exact (A_dcKit2C.ap_flipC _ _ _ _ N_SW)|]. split; [exact (A_dcKit2C.ap_sameC _ _ _ _ WDp)|].
        split; [exact (A_dcKit2C.ap_sameC _ _ _ _ WSp)|].
        split; [exact (A_dcKit2C.ap_flipC _ _ _ _ N_SP)|]. split; [exact (A_dcKit2C.ap_sameC _ _ _ _ PDp)|].
        split; [exact (A_dcKit2C.ap_sameC _ _ _ _ PSp)|].
        split; [exact (A_dcKit2C.ap_flipC _ _ _ _ N_SH)|]. split; [exact (A_dcKit2C.ap_sameC _ _ _ _ HDp)|].
        split; [exact (A_dcKit2C.ap_sameC _ _ _ _ HSp)|].
        split; [exact (A_dcKit2C.ap_flipC _ _ _ _ N_SB)|]. split; [exact (A_dcKit2C.ap_sameC _ _ _ _ BDp)|].
        split; [exact (A_dcKit2C.ap_sameC _ _ _ _ BSp)|].
        split; [exact (A_dcKit2C.ap_sameC _ _ _ _ N_WP)|]. split; [exact (A_dcKit2C.ap_sameC _ _ _ _ N_WH)|].
        split; [exact (A_dcKit2C.ap_sameC _ _ _ _ N_WB)|]. split; [exact (A_dcKit2C.ap_sameC _ _ _ _ N_PH)|].
        split; [exact (A_dcKit2C.ap_sameC _ _ _ _ N_PB)|]. exact (A_dcKit2C.ap_sameC _ _ _ _ N_HB). }
      split; [eapply A_dcKit2C.adcA_far_subC; [exact FARW| lia| lia]|].
      split; [eapply A_dcKit2C.adcA_far_subC; [exact FARP| lia| lia]|].
      split; [exact FARH|].
      split; [eapply A_dcKit2C.adcA_far_subC; [exact FARB| lia| lia]|].
      split; [eapply A_dcKit2C.adcA_far_subC; [exact FARB| lia| lia]|].
      (* BOTH (b2): the four 2-alignments the both adcA_okS ends with (the code traps unless the two prev pointers and
         the two head pointers are 2-aligned): the grants from the heap's block facts, the source's from the twin *)
      split; [clear - MP0; unfold id in MP0; Z.div_mod_to_equations; lia|].
      split; [clear - MH0; unfold id in MH0; Z.div_mod_to_equations; lia|].
      split; [clear - P16; unfold id in P16; Z.div_mod_to_equations; lia|].
      clear - H16; unfold id in H16; Z.div_mod_to_equations; lia. }
    assert (OK0 : A_dcStmt.adcA_ok0 m5 sp lo pv pd S (A0 + 32) (AW + 32) (AP + 32) (AH + 32) (AB + 32) ZA0 ZF0 0 src
                    z0 z1 wsr psr hsrc bsr ysr bW bP bH bB j0 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
    { unfold A_dcStmt.adcA_ok0. rewrite EPN. unfold src. cbn [c_ws c_hs c_lb c_sn c_hw c_pn c_pb c_po c_win c_prv c_hd
                                                             c_sb dc_src].
      unfold A_dcStmt.DC_SIZE.
      split; [exact ST5|]. split; [exact RT5|]. split; [exact FR5|]. split; [exact ZV5|]. split; [exact ZSV|].
      split; [exact ASV|]. split; [exact ZSD|]. split; [exact ASD|]. split; [exact SC5|]. split; [exact ZSS|].
      split; [exact ZNS|]. split; [exact RW5|]. split; [exact RP5|]. split; [exact HS5|]. split; [exact RB5|].
      split; [exact RY5|]. split; [exact CW|]. split; [exact CP|]. split; [exact CH|]. split; [exact CB|].
      split; [eapply (A_dcKit2C.runM_ofC m5 (DSLayout.p_window p) (2 * ds_w_size dt) (AW + 32) (2 * ds_w_size dt));
              [exact ZSW| exact ASW| exact ZNW| exact ANW| lia| lia| lia| lia| lia| lia| lia| lia]|].
      split; [eapply (A_dcKit2C.runM_ofC m5 (DSLayout.p_prev p) (2 * ds_w_size dt) (AP + 32) (2 * ds_w_size dt));
              [exact ZSP| exact ASP| exact ZNP| exact ANP| lia| lia| lia| lia| lia| lia| lia| lia]|].
      split; [eapply (A_dcKit2C.runM_ofC m5 (DSLayout.p_head p) (2 * ds_hash_size dt) (AH + 32) (2 * ds_hash_size dt));
              [exact ZSH| exact ASH| exact ZNH| exact ANH| lia| lia| lia| lia| lia| lia| lia| lia]|].
      split; [eapply (A_dcKit2C.runM_ofC m5 (DSLayout.p_pending_buf p) (4 * ds_lit_bufsize dt) (AB + 32)
                        (4 * ds_lit_bufsize dt));
              [exact ZSB| exact ASB| exact ZNB| exact ANB| lia| lia| lia| lia| lia| lia| lia| lia]|].
      eapply (A_dcKit2C.runM_ofC m5 (DSLayout.p_pending_buf p) (4 * ds_lit_bufsize dt) (AB + 32) (4 * ds_lit_bufsize dt));
        [exact ZSB| exact ASB| exact ZNB| exact ANB| lia| lia| lia| lia| lia| lia| lia| lia]. }
    (* ===== the pending_buf store, the z_stream, the five copies, the fix-ups ===== *)
    eapply (OKH RNG5 FR fc sp lo pv pd S (A0 + 32) _ m5 ZA0 ZF0 0 (AW + 32) (AP + 32) (AH + 32) (AB + 32) src
              z0 z1 wsr psr hsrc bsr ysr bW bP bH bB j0 pdj ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              y1 gp (wz RATP_A) y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31).
    - exact OKS.
    - exact OK0.
    - exact MI5.
    - unfold stk_shz0 in *. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.
      apply (ShadowKitA.shz0_sub psegs m5 (sp - 16384) 16384); [lia| lia| lia| lia| lia| exact SZ5].
    - exact NC5.
    - exact PDJ5.
    - (* ===== the post ===== *)
      intros m6 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 MU6 WM6 MI6 RT6 ST6 SZ6 NC6 ZD6 CW6 CP6 CH6 CB6.
      unfold src in MU6, CW6, CP6, CH6, CB6. cbn [dc_src c_ws c_hs c_lb c_po c_pb] in MU6, CW6, CP6, CH6, CB6.
      unfold A_dcStmt.DC_SIZE in MU6.
      replace (DSLayout.p_pending_buf p + ds_pending_out dt - DSLayout.p_pending_buf p) with (ds_pending_out dt) in CB6
        by lia.
      clear RNS WNS ANS ZNS RNW WNW ANW ZNW RNP WNP ANP ZNP RNH WNH ANH ZNH RNB WNB ANB ZNB RSS WSS ASS ZSS RSV WSV SSV
        ASV RSW WSW ASW ZSW RSP WSP ASP ZSP RSH WSH ASH ZSH RSB WSB ASB ZSB RSD WSD ASD ZSD SSD SNS SSS SRC5 SC5 ZV5
        FR5 NC5 SHZ5 MI5 RT5 ST5 RES OKS OK0 FARW FARP FARH FARB SGS SGN FP5 SFP5 PDJ5.
      (* __asan_memcpy's stack window: its shadow is zero before and after, so it leaves the stores' list *)
      unfold stk_shz0 in SZ6. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in MU6, SZ6.
      replace 512 with (Z.of_nat (nshz (sp - 192 - 4096) 4096)) in MU6
        by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.nshz_val by lia;
            clear - SP16; unfold id in SP16; Z.div_mod_to_equations; lia).
      apply (A_dcMidC.munch_drop_shzC [(sp - 192 - 4096, sp - 192)] _ m5 m6 _ _) in MU6;
        [| unfold stk_shz0 in SZ5; apply (ShadowKitA.shz0_sub psegs m5 (sp - 16384) 16384); [lia| lia| lia| lia| lia| exact SZ5]
         | exact SZ6 | lia | lia | lia].
      cbn [app] in MU6.
      match type of MU6 with munch ?W _ _ => set (W6 := W) in MU6 end.
      (* the stores: the free stack, the five grants and dest's z_stream *)
      assert (FW6 : Forall (ZdHeapKitA.kiv NLx pd sp) W6).
      { unfold W6, ZdHeapKitA.kiv.
        apply Forall_cons; [right; right; cbn [fst snd]; lia|].
        apply Forall_cons; [left; exists p0, A0, (32 + 1 * 5968); split; [exact IS0| cbn [fst snd]; lia]|].
        apply Forall_cons; [right; left; cbn [fst snd]; lia|].
        apply Forall_cons; [left; exists pW, AW, (32 + ds_w_size dt * 2); split; [exact IW0| cbn [fst snd]; lia]|].
        apply Forall_cons; [left; exists pP, AP, (32 + ds_w_size dt * 2); split; [exact IP0| cbn [fst snd]; lia]|].
        apply Forall_cons; [left; exists pH, AH, (32 + ds_hash_size dt * 2); split; [exact IH0| cbn [fst snd]; lia]|].
        apply Forall_cons; [left; exists pB, AB, (32 + ds_lit_bufsize dt * 4); split; [exact IB0| cbn [fst snd]; lia]|].
        apply Forall_nil. }
      assert (HP6 : AHEAPa L RNG5 (psa_m ps5) LH5 m6).
      { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m5 m6 _ HP5 MU6 WM6 _).
        unfold W6.
        apply Forall_cons; [cbn [fst snd]; left; left; lia|].
        apply Forall_cons; [cbn [fst snd]; right; left; exists (to_ablock (p0, A0, 32 + 1 * 5968));
                            split; [exact (INN _ IS0)| cbn; lia]|].
        apply Forall_cons.
        { cbn [fst snd]. right; left. exists (to_ablock bz). split; [exact (INO _ IZL)|].
          clear - Z1 Z2. destruct bz as [[pz Az] nz]. cbn in Z1, Z2 |- *. lia. }
        apply Forall_cons; [cbn [fst snd]; right; left; exists (to_ablock (pW, AW, 32 + ds_w_size dt * 2));
                            split; [exact (INN _ IW0)| cbn; lia]|].
        apply Forall_cons; [cbn [fst snd]; right; left; exists (to_ablock (pP, AP, 32 + ds_w_size dt * 2));
                            split; [exact (INN _ IP0)| cbn; lia]|].
        apply Forall_cons; [cbn [fst snd]; right; left; exists (to_ablock (pH, AH, 32 + ds_hash_size dt * 2));
                            split; [exact (INN _ IH0)| cbn; lia]|].
        apply Forall_cons; [cbn [fst snd]; right; left; exists (to_ablock (pB, AB, 32 + ds_lit_bufsize dt * 4));
                            split; [exact (INN _ IB0)| cbn; lia]|].
        apply Forall_nil. }
      assert (BAND6 : forall x, SHB <= x < HIGHMEM_LO -> outside W6 x).
      { intros x Hx. unfold W6. cbn [outside].
        refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ I))))))).
        - clear - Hx LOH LOS; lia.
        - pose proof (ZdHeapKitA.blk_bandA AI _ _ _ _ _ _ x HP5 (INN _ IS0) Hx) as X.
          unfold ab3_addr, ab3_size in X. cbn [fst snd] in X. clear - X; lia.
        - pose proof PDR as PDR'. unfold amem_rng, SHB, HIGHMEM_LO in PDR', Hx. clear - PDR' Hx. lia.
        - pose proof (ZdHeapKitA.blk_bandA AI _ _ _ _ _ _ x HP5 (INN _ IW0) Hx) as X.
          unfold ab3_addr, ab3_size in X. cbn [fst snd] in X. clear - X; lia.
        - pose proof (ZdHeapKitA.blk_bandA AI _ _ _ _ _ _ x HP5 (INN _ IP0) Hx) as X.
          unfold ab3_addr, ab3_size in X. cbn [fst snd] in X. clear - X; lia.
        - pose proof (ZdHeapKitA.blk_bandA AI _ _ _ _ _ _ x HP5 (INN _ IH0) Hx) as X.
          unfold ab3_addr, ab3_size in X. cbn [fst snd] in X. clear - X; lia.
        - pose proof (ZdHeapKitA.blk_bandA AI _ _ _ _ _ _ x HP5 (INN _ IB0) Hx) as X.
          unfold ab3_addr, ab3_size in X. cbn [fst snd] in X. clear - X; lia. }
      assert (SZ6' : stk_shz0 psegs m6 sp 16384).
      { unfold stk_shz0 in SZ5 |- *. eapply (A_u32.shz0_munch psegs W6 m5 m6); [lia| lia| lia| exact BAND6| exact SZ5| exact MU6]. }
      assert (AEF6 : aef_cells psegs PAEF_BLOCK PAEF_EXT m6 (sd_alloc_n d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk5 n))).
      { apply (ZdHeapKitA.aef_cells_munchI W6 m5 m6 _ AEF5 MU6 WM6). apply aef_disj_aboveC.
        unfold W6. repeat apply Forall_cons; try apply Forall_nil; cbn [fst];
          clear - LOI LOS KS0 KW0 KP0 KH0 KB0 PDI; lia. }
      assert (ATS : ATOP <= sp) by lia.
      assert (KEEP6 : forall a, 0 <= a < 2^64 ->
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK) sp a ->
                ~ A_copyCS.copyX pd a ->
                m6 (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m6 (wa a) <> None)).
      { intros a Ha HC NX. destruct (KEEP5 a Ha HC NX) as [E5 W5].
        assert (NP : ~ (pd <= a < pd + 112)) by (intros X; apply NX; left; exact X).
        split; [| intros X; apply WM6, W5, X].
        rewrite (ZdHeapKitA.munch_keep_newA AI L RNG5 (psa_m ps5) NLx (LB ++ LBL) FK m5 m5 m6 W6 sp pd a HP5 ATS MU6 FW6
                   Ha HC NP).
        exact E5. }
      (* the source's cells, its five runs and its representation at m6 *)
      assert (SRC6 : srcC m6 pv S src z0 z1 (ds_w_size dt) (ds_hash_size dt) (ds_lit_bufsize dt) wsrc psrc hsrc bsrc).
      { eapply (A_dcMidC.srcC_keep AI (map to_ablock (LB ++ LBL) ++ FK) (LB ++ LBL) sp pd m m6); [exact KEEP6| exact INL0
               | exact SRC| lia| lia| lia| exact SIV0]. }
      destruct (srcC_elim _ _ _ _ _ _ _ _ _ _ _ _ _ SRC6) as (SC6 & ZV6 & _ & _ & HS6 & _).
      unfold src in HS6. cbn [c_hd dc_src] in HS6.
      pose proof (A_dcKit2C.cbrun_keepC AI _ _ sp pd m m6 _ _ _ kW (DSLayout.p_window p) (2 * ds_w_size dt) KEEP6 INL0 IkW
                    RWm ltac:(lia) kW1 kW2 ltac:(lia) ltac:(lia) APW IHW) as RW6.
      pose proof (A_dcKit2C.cbrun_keepC AI _ _ sp pd m m6 _ _ _ kP (DSLayout.p_prev p) (2 * ds_w_size dt) KEEP6 INL0 IkP
                    RPm ltac:(lia) kP1 kP2 ltac:(lia) ltac:(lia) APP IHP) as RP6.
      pose proof (A_dcKit2C.cbrun_keepC AI _ _ sp pd m m6 _ _ _ kB (DSLayout.p_pending_buf p) (4 * ds_lit_bufsize dt)
                    KEEP6 INL0 IkB RBm ltac:(lia) kB1 kB2 ltac:(lia) ltac:(lia) APB IHB) as RB6.
      pose proof (A_dcKit2C.cbrun_keepC AI _ _ sp pd m m6 _ _ _ kB (DSLayout.p_pending_buf p) (4 * ds_lit_bufsize dt)
                    KEEP6 INL0 IkB RYm ltac:(lia) kB1 kB2 ltac:(lia) ltac:(lia) APB IHB) as RY6.
      (* a source address: a client address off dest *)
      assert (SRCA : forall k x, In k (LB ++ LBL) -> ab3_addr k <= x < ab3_addr k + ab3_size k ->
                       (pd + 112 <= x \/ x < pd) -> AddrAU.img_hi <= x ->
                       m6 (wa x) = m (wa x) /\ (wview psegs m (wa x) <> None -> wview psegs m6 (wa x) <> None)).
      { intros k x Ik Kx Dx Ix. pose proof (ZdEndA2.ablk3_factsA AI _ _ _ _ _ _ HP5 (INO _ Ik)) as (_ & _ & Tk & _).
        apply KEEP6; [lia| |].
        - right; right; left. exists (to_ablock k). split; [apply in_or_app; left; apply in_map; exact Ik|].
          destruct k as [[pk Ak] nk]. unfold ab3_addr, ab3_size in Kx. cbn in Kx |- *. lia.
        - unfold A_copyCS.copyX, LibRepA.fp_strmA, A_hookStmt.hook_XA, PAEF_BLOCK. lia. }
      assert (AT6 : ZdRepA.srep_defA_at_hz ZA0 ZF0 32 m6 (LibRepA.bmapA (d_blocks d) LBL) HA pv z dt S p gh).
      { pose proof WRV as WRV'. rewrite PS in WRV'.
        eapply (ZdRepLawsA.srep_defA_at_keep m m6); [exact SAt| | | |].
        - eapply zsrepA_keepC; [exact ZS|]. intros x Hx.
          exact (proj1 (SRCA kV x IkV ltac:(unfold ab3_addr, ab3_size; lia) ltac:(clear - APV Hx; unfold id in APV; lia) ltac:(lia))).
        - destruct WRV' as (W0 & W1 & W). split; [lia|]. split; [lia|]. intros i Hi.
          apply (proj2 (SRCA kV (pv + i) IkV ltac:(unfold ab3_addr, ab3_size; lia) ltac:(clear - APV Hi; unfold id in APV; lia) ltac:(lia))).
          apply W. lia.
        - unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE. intros P0 n0 HPn x Hx.
          destruct HPn as [E|[E|[E|[E|E]]]]; injection E as -> ->.
          + exact (proj1 (SRCA kS x IkS ltac:(unfold ab3_addr, ab3_size; lia) ltac:(clear - APS Hx; unfold id in APS; lia) ltac:(lia))).
          + rewrite DZ10 in Hx. exact (proj1 (SRCA kW x IkW ltac:(unfold ab3_addr, ab3_size; lia) ltac:(clear - APW Hx; unfold id in APW; lia) ltac:(lia))).
          + rewrite DZ11 in Hx. exact (proj1 (SRCA kP x IkP ltac:(unfold ab3_addr, ab3_size; lia) ltac:(clear - APP Hx; unfold id in APP; lia) ltac:(lia))).
          + rewrite DZ12 in Hx. exact (proj1 (SRCA kH x IkH ltac:(unfold ab3_addr, ab3_size; lia) ltac:(clear - APH Hx; unfold id in APH; lia) ltac:(lia))).
          + rewrite DZ13 in Hx. exact (proj1 (SRCA kB x IkB ltac:(unfold ab3_addr, ab3_size; lia) ltac:(clear - APB Hx; unfold id in APB; lia) ltac:(lia))).
        - unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE. intros P0 n0 HPn a Ha.
          destruct HPn as [E|[E|[E|[E|[E|E]]]]]; injection E as -> ->.
          + exact (A_dcMidC.blk_shadow_eqC AI L RNG0 RNG5 _ _ _ _ m m6 kV a HP0 (INL0 _ IkV) HP6 (INO _ IkV) ltac:(unfold ab3_addr, ab3_size; lia)).
          + exact (A_dcMidC.blk_shadow_eqC AI L RNG0 RNG5 _ _ _ _ m m6 kS a HP0 (INL0 _ IkS) HP6 (INO _ IkS) ltac:(unfold ab3_addr, ab3_size; lia)).
          + rewrite DZ10 in Ha.
            exact (A_dcMidC.blk_shadow_eqC AI L RNG0 RNG5 _ _ _ _ m m6 kW a HP0 (INL0 _ IkW) HP6 (INO _ IkW) ltac:(unfold ab3_addr, ab3_size; lia)).
          + rewrite DZ11 in Ha.
            exact (A_dcMidC.blk_shadow_eqC AI L RNG0 RNG5 _ _ _ _ m m6 kP a HP0 (INL0 _ IkP) HP6 (INO _ IkP) ltac:(unfold ab3_addr, ab3_size; lia)).
          + rewrite DZ12 in Ha.
            exact (A_dcMidC.blk_shadow_eqC AI L RNG0 RNG5 _ _ _ _ m m6 kH a HP0 (INL0 _ IkH) HP6 (INO _ IkH) ltac:(unfold ab3_addr, ab3_size; lia)).
          + rewrite DZ13 in Ha.
            exact (A_dcMidC.blk_shadow_eqC AI L RNG0 RNG5 _ _ _ _ m m6 kB a HP0 (INL0 _ IkB) HP6 (INO _ IkB) ltac:(unfold ab3_addr, ab3_size; lia)). }
      (* every range's shadow at m6 *)
      destruct (A_dcMidC.blk_rangeC AI L RNG5 _ _ m6 bz pd 112 HP6 (INO _ IZL) Z1 Z2 ltac:(clear - WSR HSR LBR; lia) PD8 ltac:(first [reflexivity | lia]))
        as (_ & _ & _ & ZD6s & _).
      destruct (A_dcMidC.blk_rangeC AI L RNG5 _ _ m6 _ (A0 + 32) 5968 HP6 (INN _ IS0) ltac:(unfold ab3_addr; cbn; clear; lia)
                  ltac:(unfold ab3_addr, ab3_size; cbn; clear; lia) ltac:(lia) ltac:(clear - MS0; unfold id in MS0; Z.div_mod_to_equations; lia)
                  ltac:(first [reflexivity | lia])) as (_ & _ & _ & ZNS6 & _).
      destruct (A_dcMidC.blk_rangeC AI L RNG5 _ _ m6 _ (AW + 32) (2 * ds_w_size dt) HP6 (INN _ IW0)
                  ltac:(unfold ab3_addr; cbn; clear; lia) ltac:(unfold ab3_addr, ab3_size; cbn; clear; lia) ltac:(lia)
                  ltac:(clear - MW0; unfold id in MW0; Z.div_mod_to_equations; lia) W8) as (_ & _ & _ & ZNW6 & _).
      destruct (A_dcMidC.blk_rangeC AI L RNG5 _ _ m6 _ (AP + 32) (2 * ds_w_size dt) HP6 (INN _ IP0)
                  ltac:(unfold ab3_addr; cbn; clear; lia) ltac:(unfold ab3_addr, ab3_size; cbn; clear; lia) ltac:(lia)
                  ltac:(clear - MP0; unfold id in MP0; Z.div_mod_to_equations; lia) W8) as (_ & _ & _ & ZNP6 & _).
      destruct (A_dcMidC.blk_rangeC AI L RNG5 _ _ m6 _ (AH + 32) (2 * ds_hash_size dt) HP6 (INN _ IH0)
                  ltac:(unfold ab3_addr; cbn; clear; lia) ltac:(unfold ab3_addr, ab3_size; cbn; clear; lia) ltac:(lia)
                  ltac:(clear - MH0; unfold id in MH0; Z.div_mod_to_equations; lia) H8) as (_ & _ & _ & ZNH6 & _).
      destruct (A_dcMidC.blk_rangeC AI L RNG5 _ _ m6 _ (AB + 32) (4 * ds_lit_bufsize dt) HP6 (INN _ IB0)
                  ltac:(unfold ab3_addr; cbn; clear; lia) ltac:(unfold ab3_addr, ab3_size; cbn; clear; lia) ltac:(lia)
                  ltac:(clear - MB0; unfold id in MB0; Z.div_mod_to_equations; lia) LB8) as (_ & _ & _ & ZNB6 & _).
      (* the copy's block map *)
      assert (ND5 : List.NoDup [Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 n); Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 n); Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 n);
                                Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 n); Z.to_N n]).
      { rewrite TK1, TK2, TK3, TK4. exact (nodup5C n AN0 AN1). }
      destruct (ZdHeapKitA.bmap5A (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 n)) (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 n)) (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 n))
                  (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 n)) (Z.to_N n) (pB, 32 + ds_lit_bufsize dt * 4) (pH, 32 + ds_hash_size dt * 2)
                  (pP, 32 + ds_w_size dt * 2) (pW, 32 + ds_w_size dt * 2) (p0, 32 + 1 * 5968)
                  (pB, AB, 32 + ds_lit_bufsize dt * 4) (pH, AH, 32 + ds_hash_size dt * 2) (pP, AP, 32 + ds_w_size dt * 2)
                  (pW, AW, 32 + ds_w_size dt * 2) (p0, A0, 32 + 1 * 5968) (d_blocks d) LBL ND5) as (L4 & L3 & L2 & L1 & L0).
      cbv zeta in L4, L3, L2, L1, L0.
      (* ===== the copy's representation: layer D ===== *)
      set (DCt := DCPY dt n (bor bW) (bor bP) (bor bB)).
      assert (ELW : arr_len (ds_window DCt) = 2 * ds_w_size dt) by apply A_dcBlit2A.dcpy14_wlenA.
      assert (ELP : arr_len (ds_prev DCt) = ds_w_size dt) by apply A_dcBlit2A.dcpy14_plenA.
      assert (ELH : arr_len (ds_head DCt) = ds_hash_size dt) by (rewrite <- DZ12; reflexivity).
      assert (ELB : arr_len (ds_pending_buf DCt) = 4 * ds_lit_bufsize dt) by apply A_dcBlit2A.dcpy14_blenA.
      assert (EB0 : ds_self_blk DCt = Z.to_N n) by reflexivity.
      assert (EB1 : ds_window_blk DCt = Some (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 n))) by reflexivity.
      assert (EB2 : ds_prev_blk DCt = Some (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 n))) by reflexivity.
      assert (EB3 : ds_head_blk DCt = Some (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 n))) by reflexivity.
      assert (EB4 : ds_pending_buf_blk DCt = Some (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 n))) by reflexivity.
      assert (BLK6 : ZdRepA.dsk_blocksA 32 (LibRepA.bmapA (NB5c n (ds_w_size dt) (ds_hash_size dt) (ds_lit_bufsize dt)
                                                             pB pH pP pW p0 ++ d_blocks d) (NLx ++ LBL))
                       DCt (A0 + 32) (DSLayout.DSP pd (AW + 32) (AP + 32) (AH + 32) (AB + 32))).
      { clearbody DCt.
        unfold ZdRepA.dsk_blocksA, ZdRepA.sgrant_atA, ZRepA.grant_atA, ZdRepA.dsk_boutA, ZdRepA.blk_outA.
        cbn [DSLayout.p_window DSLayout.p_prev DSLayout.p_head DSLayout.p_pending_buf].
        rewrite ELW, ELP, ELH, ELB, EB0, EB1, EB2, EB3, EB4.
        unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE.
        split; [exists (p0, A0, 32 + 1 * 5968); split; [exact L0| cbn [fst snd]; lia]|].
        split; [exists (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 n)); split; [reflexivity|];
                exists (pW, AW, 32 + ds_w_size dt * 2); split; [exact L1| cbn [fst snd]; lia]|].
        split; [exists (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 n)); split; [reflexivity|];
                exists (pP, AP, 32 + ds_w_size dt * 2); split; [exact L2| cbn [fst snd]; lia]|].
        split; [exists (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 n)); split; [reflexivity|];
                exists (pH, AH, 32 + ds_hash_size dt * 2); split; [exact L3| cbn [fst snd]; lia]|].
        split; [exists (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 n)); split; [reflexivity|];
                exists (pB, AB, 32 + ds_lit_bufsize dt * 4); split; [exact L4| cbn [fst snd]; lia]|].
        intros b blk Hb Lb. unfold LibRepA.def_blksA, LibRepA.oblkA in Hb.
        rewrite EB0, EB1, EB2, EB3, EB4 in Hb. cbn [app In] in Hb.
        destruct Hb as [<-|[<-|[<-|[<-|[<-|[]]]]]].
        + rewrite L0 in Lb. injection Lb as <-. cbn [fst snd]. lia.
        + rewrite L1 in Lb. injection Lb as <-. cbn [fst snd]. lia.
        + rewrite L2 in Lb. injection Lb as <-. cbn [fst snd]. lia.
        + rewrite L3 in Lb. injection Lb as <-. cbn [fst snd]. lia.
        + rewrite L4 in Lb. injection Lb as <-. cbn [fst snd]. lia. }
      assert (APT6 : ZdRepA.dsk_apartA pd (A0 + 32) (DSLayout.DSP pd (AW + 32) (AP + 32) (AH + 32) (AB + 32)) DCt).
      { clearbody DCt. unfold ZdRepA.dsk_apartA.
        cbn [DSLayout.p_window DSLayout.p_prev DSLayout.p_head DSLayout.p_pending_buf].
        rewrite ELW, ELP, ELH, ELB. unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE.
        cbn [ZdRepA.all_apartA]. split.
        - apply (ZdHeapKitA.apart_oneA AI L RNG5 (psa_m ps5) LH5 m5 bz pd 112 (rev NLx)); [exact HP5| exact (INO _ IZL)
                 | intros b' Hb'; apply INN; apply in_rev; exact Hb'
                 | intros X; apply in_map_iff in X as (x & Ex & Hx); apply in_rev in Hx; exact (XNE x bz Hx IZL Ex)
                 | exact Z1| exact Z2| lia|].
          cbn [rev app NLx]. repeat apply Forall2_cons; try apply Forall2_nil; unfold ab3_addr, ab3_size; cbn [fst snd];
            clear - WSR HSR LBR; lia.
        - pose proof (ZdHeapKitA.all_apart_blocksA AI L RNG5 (psa_m ps5) LH5 m5 (rev NLx)
                        [(A0 + 32, 5968); (AW + 32, 2 * ds_w_size dt); (AP + 32, 2 * (ds_w_size dt));
                         (AH + 32, 2 * ds_hash_size dt); (AB + 32, 4 * ds_lit_bufsize dt)] HP5
                        ltac:(intros b' Hb'; apply INN; apply in_rev; exact Hb') NDR
                        ltac:(cbn [rev app NLx]; repeat apply Forall2_cons; try apply Forall2_nil;
                              unfold ab3_addr, ab3_size; cbn [fst snd]; clear - WSR HSR LBR; lia)) as AA.
          cbn [ZdRepA.all_apartA] in AA. exact AA. }
      assert (PLC6 : A_dcRepA.dc_placeA dt (A0 + 32) pd (AW + 32) (AP + 32) (AH + 32) (AB + 32)).
      { unfold A_dcRepA.dc_placeA. rewrite DZ10, DZ11, DZ12, DZ13. unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE.
        split; [clear - MS0; unfold id in MS0; Z.div_mod_to_equations; lia|]. split; [lia|]. split; [lia|].
        split; [exact MNS|].
        split; [clear - MW0; unfold id in MW0; Z.div_mod_to_equations; lia|]. split; [lia|]. split; [lia|].
        split; [exact MNW|].
        split; [clear - MP0; unfold id in MP0; Z.div_mod_to_equations; lia|]. split; [lia|]. split; [lia|].
        split; [exact MNP|].
        split; [clear - MH0; unfold id in MH0; Z.div_mod_to_equations; lia|]. split; [lia|]. split; [lia|].
        split; [exact MNH|].
        split; [clear - MB0; unfold id in MB0; Z.div_mod_to_equations; lia|]. split; [lia|]. split; [lia|].
        split; [exact MNB|].
        exact (conj PDI PDR). }
      assert (CR : ZdRepA.srep_defA_at_hz ZA0 ZF0 32 m6
                     (LibRepA.bmapA (NB5c n (ds_w_size dt) (ds_hash_size dt) (ds_lit_bufsize dt) pB pH pP pW p0
                                     ++ d_blocks d) (NLx ++ LBL))
                     HA pd z DCt (A0 + 32) (DSLayout.DSP pd (AW + 32) (AP + 32) (AH + 32) (AB + 32)) gh).
      { exact (A_dcRepA.copy_srep_atA m6 (LibRepA.bmapA (d_blocks d) LBL) _ HA pv pd z dt S p gh (A0 + 32) (AW + 32)
                 (AP + 32) (AH + 32) (AB + 32) _ _ _ _ _ b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 z0 z1
                 wsr psr hsrc bsr ysr bW bP bH bB
                 AT6 (A_dcOpenC.deq_symC ds dt DQ SY) SC6 NC6 ZV6 ZD6 RW6 CW6 RP6 CP6 HS6 CH6 RB6 RY6 CB6
                 LJW LJP LJH LJB PD0 PD8
                 ltac:(clear - MS0; unfold id in MS0; Z.div_mod_to_equations; lia) ZD6s ZNS6 ZNW6 ZNP6 ZNH6 ZNB6
                 BLK6 APT6 PLC6). }
      (* ===== copy_postA's Some branch ===== *)
      unfold A_copyCS.copy_postA. cbv beta iota zeta.
      assert (USP : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
      rewrite USP.
      split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_of_le _ _ _ LE5)|].   (* release path *)
      exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR, fc, m6,
        (NB5c n (ds_w_size dt) (ds_hash_size dt) (ds_lit_bufsize dt) pB pH pP pW p0), NLx.
      split; [reflexivity|].
      split; [exact FRM0|].
      split; [reflexivity|].
      split; [cbn [d_alloc_n sd_alloc_n]; rewrite TK5; lia|].
      split.
      { intros b Hb. cbn [map fst In] in Hb. cbn [d_alloc_n sd_alloc_n]. rewrite TK5.
        rewrite TK1, TK2, TK3, TK4 in Hb.
        destruct Hb as [<-|[<-|[<-|[<-|[<-|[]]]]]]; rewrite Z2N.id by (clear - AN0 AN1; lia); clear - AN0 AN1; lia. }
      split; [cbn [map fst]; exact ND5|].
      split; [cbn; repeat split|].
      split.
      { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_perm AI _ _ _ _ _ _ _ HP6).
        unfold LH5. rewrite !map_app. apply Permutation_app_tail. apply Permutation_app_swap_app. }
      split; [exact SO5|].
      split; [exact AEF6|].
      split; [exact MI6|]. split; [exact RT6|]. split; [exact ST6|]. split; [exact SZ6'|].
      split; [exact KEEP6|].
      split; [cbv [Z_OK]; lia|].
      split; [reflexivity|].
      split.
      { change (Permutation [Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 n); Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 n); Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 n);
                             Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 n); Z.to_N n]
                            (rev [Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 n); Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 n); Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 n);
                                  Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 n); Z.to_N n])).
        apply Permutation_rev. }
      split.
      { eapply (A_dcRepA.copy_srep_defA DEQ_DC14 RDI_DC14 PH_DEQ); [exact DQ| exact R4| exact LG| exact SY| exact RD| exact RDS|].
        exists (A0 + 32), (DSLayout.DSP pd (AW + 32) (AP + 32) (AH + 32) (AB + 32)), gh. exact CR. }
      unfold A12_keepA.keep_def12A. repeat split.
  Qed.
End OkTail.
