(*                           (                         , my share by          's handover                                   ;            MINE          ): this text is          's draft                                  byte for byte below this comment (statements and proofs unchanged,     ). RELABEL DATA CHECK (                  ): the numeric literals outside comments are: none; NO literal from image data. Image values only by AddrAU / AddrAUo names (addr-audit OK);      no T ABase / PenvA / ArmStmtA / SpineStmtA. Data objects byte-equal AU r2 vs 11-15 Both per          's dis compare (header below). *)
(*                      (                          helper;                      ;            row): AU twin by the 11-15 Both
   route (port_r4 +            , retarget_r5 +            ;                          ,                   ), then                 
   (REVIEW decisions / fixed-table aliases / AddrAUo struct names / comment addresses): {}. Dis compare AU r2 vs 17b Both:
   EQUAL up to addresses (                   ,          ; data objects EQUAL). *)
(*            (shared C5               , rules                ):                                  ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                 3 border Require(s) re-pointed at the twin's D17b/ texts, 19 line(s) changed; nothing else differs *)
(* b2 (                ), seat of             ,             the both image's edition of                     (ASan text md5                                 ): its Require lines and qualified names point at Both/, and the numbers of its rules are re-ported; one Require of the ASan text (two lines there) is one line here. Comments below are the ASan text's and may name ASan numbers. *)
(* g-residue (inflate() on ASan, the G4 lift "rH",          ,           ):           's InflHdLoopAT (the header loop,
   T form) with a heap fact HP read through, the twin of its KEEP premise: hloop_stmtATH HP is hloop_stmtAT plus
   `forall p M2, p <= ca_NO v -> MFRAMEAH v hb g put p M M2 -> HP v RNG M2`, carried along the induction as KEEP is
   (MFRAMEAH_refl at an arm, MFRAMEAH_trans past an ARun). A non-header arm takes HP at its entry, so G4's heap-form arms
   (InflA_G4Sa.arm_stmtA_H) enter through arm_stmtATH_of_H; a heap-free arm through arm_stmtATH_of_T. The proof is
   InflHdLoopAT's, step for step. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateGarbBase InflateGarb InflateInv InflateInvKit InflateInvLoop InflateInvC GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InfcLoop InflateHmBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflHdS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflHd2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflHdLoop. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require InflHdOrd.   (* model lemmas, qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflLoop6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdSA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdFrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdLoopA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflArmT6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflHdLoopAT.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Stmts.
  Variable HP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint -> (word -> option byte) -> Prop.

  (** a non-header arm in the header loop's form: the crc tables' shadow and HP at its entry *)
  Definition arm_stmtATH (m : Z) : Prop :=
    forall (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (w : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (R : bvmap 5 word) (M : word -> option byte),
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 M -> HP v RNG M ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) = m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ENTRYA v w R M ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvC.pinvc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WN v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_TOT0 v) w ->
      exists R' M' pc',
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm m)) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_postA v w M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.dispatch OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_flush v) w) R' M' pc'.

  Lemma arm_stmtATH_of_T : forall m, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflArmT6a.arm_stmtAT m -> arm_stmtATH m.
  Proof. intros m H v RNG w R M KT _. exact (H v RNG w R M KT). Qed.

  Lemma arm_stmtATH_of_H : forall m, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.arm_stmtA_H m HP -> arm_stmtATH m.
  Proof.
    intros m H v RNG w R M _ HH C FP Hm HE Hp.
    destruct (H v RNG w R M C FP Hm HE Hp HH) as (R' & M' & pc' & MS & P & _).
    exists R', M', pc'. split; [exact MS | exact P].
  Qed.

  (** the header loop, HP read through every frame from its entry *)
  Definition hloop_stmtATH : Prop :=
    forall (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (w : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (R : bvmap 5 word) (M : word -> option byte) (hb : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hbufsA)
           (g : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gz_header),
      (forall (p : Z) (M2 : word -> option byte), p <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.MFRAMEAH v hb g (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w)) p M M2 ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 M2) ->
      (forall (p : Z) (M2 : word -> option byte), p <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.MFRAMEAH v hb g (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w)) p M M2 ->
         HP v RNG M2) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hctxA v RNG hb g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi.ZiHdKept.hfit g ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ENTRYA v w R M ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvC.pinvc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WN v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_TOT0 v) w ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v) hb g ->
      let '(stop, x') := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHead.inf_loop_h OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_flush v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflatePHead.whd w (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v), g) in
      exists R' M',
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w)))) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.stop_pcA stop)) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hdl_postA v w hb g stop x' R' M'
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.MFRAMEAH v hb (snd x') (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (fst x'))) M M'.

  Lemma hloop_stmtATH_of_T : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflArmT6a.hloop_stmtAT -> hloop_stmtATH.
  Proof. intros H v RNG w R M hb g KT _. exact (H v RNG w R M hb g KT). Qed.
End Stmts.

(* ---- the loop ---- *)
Section HLoopTH.
  Variable HP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint -> (word -> option byte) -> Prop.
  Hypothesis ARMSN : forall m, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.HEAD <= m <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.SYNC -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHmBridge.is_hdr m = false -> arm_stmtATH HP m.
  Hypothesis HARMS : forall m, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHmBridge.is_hdr m = true -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflArmT6a.harm_stmtAT m.

  (** one step, either kind of arm, with the tables' shadow and HP at the entry *)
  Lemma hdl_stepATH : forall v RNG u g R M hb,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hctxA v RNG hb g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_head (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s u) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ENTRYA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflatePHead.whd u 0) R M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvC.pinvc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WN v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_TOT0 v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflatePHead.whd u 0) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v) hb g ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 M -> HP v RNG M ->
    exists R' M' pc',
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s u)))) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.harm_postA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflatePHead.whd u 0) hb g M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHead.dispatch_h OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_flush v) (u, g)) R' M' pc'.
  Proof using ARMSN HARMS.
    intros v RNG u g R M hb C FP HH HC Hh HE P HR CK HPM.
    pose proof (pinv_mode_rangeA v (whd u 0) P) as Hm. change (is_mode (w_s (whd u 0))) with (is_mode (w_s u)) in Hm.
    destruct (InflateHmBridge.is_hdr (is_mode (w_s u))) eqn:Eh.
    - destruct (HARMS _ Eh v RNG (whd u 0) R M hb g CK C FP HH HC eq_refl HE P HR) as (R' & M' & pc' & Hms & HP').
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdLoop.whd_self u (ca_hd v) Hh) in HP'. exists R', M', pc'. split; [exact Hms | exact HP'].
    - destruct (ARMSN _ Hm Eh v RNG (whd u 0) R M CK HPM C FP eq_refl HE P) as (R' & M' & pc' & Hms & HP').
      pose proof (ia_I0 v C) as CI0. pose proof (ia_P0 v C) as CP0.
      destruct (InfcLoop.dispatch_okc ivar_16 (ca_flush v) (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) ltac:(lia) ltac:(lia)
                  (whd u 0) P) as [_ A].
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdLoop.apostc_res _ _ _ _ _ _ A) as (E0 & P1).
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdLoop.dispatch_h_plain_hd ivar_16 (ca_flush v) u g (ca_hd v) Hh Eh).
      exists R', M', pc'. split; [exact Hms|].
      exact (harm_post_of0A v C RNG hb g (whd u 0) _ M R' M' pc' HC E0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdLoop.pinvc_put0 _ _ _ _ _ P) P1 HR HP').
  Qed.

  Lemma hloop_simATH_n : forall n v RNG hb g0 u g R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hctxA v RNG hb g0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi.ZiHdKept.hfit g0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_head (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s u) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvC.pinvc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WN v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_TOT0 v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflatePHead.whd u 0) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.PHI (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflatePHead.whd u 0) < Z.of_nat n ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ENTRYA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflatePHead.whd u 0) R M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v) hb g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi.ZiHdKept.hrel g0 g ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U.InflHdOrd.HORD g0 (u, g) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.CLRSA hb g0 g M ->
    (forall p M2, p <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.MFRAMEAH v hb g0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r u)) p M M2 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 M2) ->
    (forall p M2, p <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.MFRAMEAH v hb g0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r u)) p M M2 -> HP v RNG M2) ->
    let '(stop, x') := match OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.iterK_nat n (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdLoopA.mstep_hA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_flush v)) (u, g) with inl x' => (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.SLeave, x') | inr r => r end in
    exists R' M',
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s u)))) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.stop_pcA stop)) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hdl_postA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflatePHead.whd u 0) hb g0 stop x' R' M'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.MFRAMEAH v hb g0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r u)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (fst x'))) M M' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.CLRSA hb g0 (snd x') M'.
  Proof using ARMSN HARMS.
    induction n as [|n IH]; intros v RNG hb g0 u g R M C FP HH HC0 HF0 Hh P Hphi HE HR HK HO HCL KEEP KH.
    { exfalso. pose proof (InfcLoop.PHI_nonneg _ _ _ _ _ P). lia. }
    cbn [iterK_nat]. unfold mstep_hA at 1.
    pose proof (ia_I0 v C) as CI0. pose proof (ia_P0 v C) as CP0.
    assert (HC : hctxA v RNG hb g) by exact (hctxA_hrel v RNG hb g0 g M HC0 HK HR).
    assert (HF : ZiHdKept.hfit g) by exact (ZiHdKept.hfit_hrel g0 g HF0 HK).
    destruct (InfcLoop.dispatch_okc ivar_16 (ca_flush v) (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) ltac:(lia) ltac:(lia)
                (whd u 0) P) as [_ A].
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdLoop.apostc_res _ _ _ _ _ _ A) as (_ & PB).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdLoop.pinvc_put0 _ _ _ _ _ P) as Pu0. change (ir_put (w_r (whd u 0))) with (ir_put (w_r u)) in Pu0.
    pose proof (KEEP _ M (pinvc_put_noA _ _ _ _ _ P) (InflHdLoopAT.MFRAMEAH_refl v hb g0 (ir_put (w_r u)) M)) as CK.
    pose proof (KH _ M (pinvc_put_noA _ _ _ _ _ P) (InflHdLoopAT.MFRAMEAH_refl v hb g0 (ir_put (w_r u)) M)) as HPM.
    destruct (hdl_stepATH v RNG u g R M hb C FP HH HC Hh HE P HR CK HPM) as (R2 & M2 & pc2 & Hms2 & HPOST).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdLoop.hstep_rel ivar_16 (ca_flush v) u g (ca_hd v) Hh) as REL.
    pose proof (ZiHdKept.hk_dispatch_h ivar_16 (ca_flush v) (u, g) I HF) as K1. cbn [snd] in K1.
    pose proof (InflHdOrd.HORD_step ivar_16 (ca_flush v) g0 (u, g) HO) as HO1.
    pose proof (InflHdOrd.clear_entry ivar_16 (ca_flush v) g0 (u, g) HO) as (CEx & CEn & CEc).
    destruct (dispatch_h ivar_16 (ca_flush v) (u, g)) as [[] [u1 g1] | [u1 g1] | rc [u1 g1]];
      destruct (dispatch ivar_16 (ca_flush v) (whd u 0)) as [[] w2 | w2 | rc2 w2];
      cbn [amap InflateHmBridge.hrel fst ZiHdKept.hres_hdr snd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHd2.ares_w InflHdOrd.hdres_x] in REL, K1, PB, CEx, CEn, CEc;
      try contradiction.
    - (* run: the next arm, from u1; the KEEP and HP premises move to M2 *)
      destruct REL as [_ S]. destruct A as [P2 Hlt].
      destruct HPOST as (Hpc & HE1 & HSB & HMF & Hh1 & HR1 & HCLs).
      pose proof (ZiHdKept.hrel_trans g0 g g1 HK K1) as HK1.
      assert (P1 : pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) (whd u1 0) /\ PHI (whd u1 0) = PHI w2).
      { destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdLoop.srel_whd0 u1 w2 (ca_hd v) S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdLoop.pinvc_head0 _ _ _ _ _ P2)) as [E | (l & E & D & L)];
          rewrite E;
          [split; [exact P2 | reflexivity] | split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdLoop.pinvc_wl _ _ _ _ w2 l D L P2) | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdLoop.PHI_wl]]. }
      destruct P1 as [P1 EPHI].
      assert (Pb1 : ir_put (w_r u1) <= ca_NO v) by (rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdLoop.srel_put _ _ S); exact PB).
      pose proof (CLRSA_step v C RNG hb g0 g g1 M M2 (ir_put (w_r u)) (ir_put (w_r u1)) HC0 HK HR Pu0 Pb1 HMF HCL HCLs
                    CEx CEn CEc) as HCL1.
      pose proof (MFRAMEAH_widen v hb g g0 _ _ M M2 (hfpA6_hrel M _ hb g0 g HK HR) HMF) as HMF0.
      assert (KEEP1 : forall p M3, p <= ca_NO v -> MFRAMEAH v hb g0 (ir_put (w_r u1)) p M2 M3 -> Ck6aStmt.ck_tabs_shz0 M3)
        by (intros p M3 Hp H3; exact (KEEP p M3 Hp (MFRAMEAH_trans v hb g0 g0 _ _ _ M M2 M3 HMF0 H3 (fun x X => X)))).
      assert (KH1 : forall p M3, p <= ca_NO v -> MFRAMEAH v hb g0 (ir_put (w_r u1)) p M2 M3 -> HP v RNG M3)
        by (intros p M3 Hp H3; exact (KH p M3 Hp (MFRAMEAH_trans v hb g0 g0 _ _ _ M M2 M3 HMF0 H3 (fun x X => X)))).
      specialize (IH v RNG hb g0 u1 g1 R2 M2 C FP HH HC0 HF0 Hh1 P1 ltac:(lia) HE1 HR1 HK1 HO1 HCL1 KEEP1 KH1). revert IH.
      destruct (iterK_nat n (mstep_hA (ca_flush v)) (u1, g1)) as [x3|[stop x3]];
        intros (R3 & M3 & Hms3 & (HLP & Hh3 & HR3 & HK3) & HF3 & HCL3);
        exists R3, M3;
        (split; [eapply mstepsF_trans; [rewrite Hpc in Hms2; exact Hms2 | exact Hms3]|]);
        (split; [split; [| split; [exact Hh3 | split; [exact HR3 | exact HK3]]]|]);
        [ exact (loop_postA_reanchor v (whd u 0) (whd u1 0) _ _ R3 M3 (same_blocksA_head _ _ 0 HSB) HLP)
        | split; [exact (MFRAMEAH_trans v hb g0 g0 _ _ _ M M2 M3 HMF0 HF3 (fun x X => X)) | exact HCL3]
        | exact (loop_postA_reanchor v (whd u 0) (whd u1 0) _ _ R3 M3 (same_blocksA_head _ _ 0 HSB) HLP)
        | split; [exact (MFRAMEAH_trans v hb g0 g0 _ _ _ M M2 M3 HMF0 HF3 (fun x X => X)) | exact HCL3] ].
    - (* leave *)
      destruct HPOST as (Hpc & HL & HMF & Hh1 & HR1 & HCLs). exists R2, M2.
      assert (Pb1 : ir_put (w_r u1) <= ca_NO v) by (rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdLoop.srel_put _ _ REL); exact PB).
      split; [rewrite Hpc in Hms2; exact Hms2|].
      split; [split; [exact HL|]; split; [exact Hh1|]; split; [exact HR1 | exact (ZiHdKept.hrel_trans g0 g g1 HK K1)]|].
      split; [exact (MFRAMEAH_widen v hb g g0 _ _ M M2 (hfpA6_hrel M _ hb g0 g HK HR) HMF)|].
      exact (CLRSA_step v C RNG hb g0 g g1 M M2 (ir_put (w_r u)) (ir_put (w_r u1)) HC0 HK HR Pu0 Pb1 HMF HCL HCLs
               CEx CEn CEc).
    - (* return *)
      destruct HPOST as (Hpc & HL & HMF & Hh1 & HR1 & HCLs). exists R2, M2.
      assert (Pb1 : ir_put (w_r u1) <= ca_NO v) by (rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdLoop.srel_put _ _ (proj2 REL)); exact PB).
      split; [rewrite Hpc in Hms2; exact Hms2|].
      split; [split; [exact HL|]; split; [exact Hh1|]; split; [exact HR1 | exact (ZiHdKept.hrel_trans g0 g g1 HK K1)]|].
      split; [exact (MFRAMEAH_widen v hb g g0 _ _ M M2 (hfpA6_hrel M _ hb g0 g HK HR) HMF)|].
      exact (CLRSA_step v C RNG hb g0 g g1 M M2 (ir_put (w_r u)) (ir_put (w_r u1)) HC0 HK HR Pu0 Pb1 HMF HCL HCLs
               CEx CEn CEc).
  Qed.

  (** the header loop with the crc tables' shadow and HP threaded *)
  Theorem hloop_simATH : hloop_stmtATH HP.
  Proof using ARMSN HARMS.
    intros v RNG w R M hb g KEEP KH C FP HH HC HF HE HP0 HR.
    rewrite inf_loop_h_mstepA, iterZ_nat. cbn [fst].
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdLoop.pinvc_head0 _ _ _ _ _ HP0) as H0.
    pose proof (InfcLoop.PHI_fuel _ _ _ _ w HP0) as Hf. pose proof (InfcLoop.PHI_nonneg _ _ _ _ w HP0) as Hn.
    rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHd2.whd_whd0 w (ca_hd v) H0) in HE, HP0.
    pose proof (hloop_simATH_n (Z.to_nat (64 * (ic_avail_in (w_c w) + ic_avail_out (w_c w) + 64))) v RNG hb g
                  (whd w (ca_hd v)) g R M C FP HH HC HF eq_refl HP0
                  ltac:(rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHd2.whd_whd0 w (ca_hd v) H0); lia) HE HR (ZiHdKept.hrel_refl g)
                  (InflHdOrd.HORD_entry g (whd w (ca_hd v))) (CLRSA_noclr hb g g M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdS.NOCLR_refl g)) KEEP KH) as X.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHd2.whd_whd0 w (ca_hd v) H0) in X.
    exact (hloop_narrowA v w M hb g
             (fun stop R' M' => mstepsF s6a_segs RNG (mkst R (zw (pca_arm (is_mode (w_s w)))) M s6a_rom)
                                        (mkst R' (zw (stop_pcA stop)) M' s6a_rom)) _ HR X).
  Qed.
End HLoopTH.
End FXG.
