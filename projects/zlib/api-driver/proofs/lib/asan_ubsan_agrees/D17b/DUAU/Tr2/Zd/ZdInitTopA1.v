(*                        (                                    ;            row Zd/ZdInitTopA1:            , handed over by
                     ,                       /          ): EDITION 1 of D17b/DUAU/Tr2/Zd/ZdInitTopA1.v =         's Both-route port
   (port_r4 +             + retarget_r5,           ; no retarget change;     decscan 0 hits) of the 11-15 Both text:
   that port copy (md5                                 ) with this one comment prepended, every other byte unchanged.
   RELABEL DATA CHECK (           ): no numeric literal in the text is an image-data value; each is a code / layout
   value (z_stream offsets 48 / 56 / 64 / 80 / 88 / 112, deflate_state size 5968 and the field offsets of its zbody
   lemmas, the frame 176 / 128 + 48, the stack 4096 / 8192), held to the AU code by the AU walk and statement texts it
   applies. The port's own headers follow. *)
(*            (shared C5               , rules                ):                               ,                 11-15 text                                (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                  3 border Require(s) re-pointed at the twin's D17b/ texts, 4 full-path use(s) of shared modules that leave the cone written at the twin's path, 25 line(s) changed; nothing else differs *)
(*        (                ), seat of              (lent by             ),             the BOTH twin of                     
   (template md5                                 ; rule 4c). The Require lines and the whole-path names of bound
   texts are re-bound to their Both twins. ONE head changes, as the laid both walk contract forces
   (Both/DUA/Zd/A_diStmt's adiA_sS, cited as A_di2F.adiA_sS_ok): [after_sA]'s machine state at the state's zalloc
   call has the both code's registers: s3 = DI_SIZE, s5 = the shadow address of strm +80, s6 = wrap, s7 = the
   FIXED-UP windowBits (Deflate.di_wb9 wb: the both code does the fix-up before the call), s8 = the shadow address of
   strm +64 (the template: s3 = the shadow address of strm +64, s5 = wrap, s6 = the raw windowBits, s7 = a free word
   y23, s8 = the shadow address of strm +80); the binder y23 is gone. The frame premise is the template's (five junk
   slots). No premise is added or removed. Inside the proof: the both contract takes the fixed-up windowBits, and
   its frame after the set-up stores leaves the junk in slots 0 and 24 (j0, j24). The template's head follows. *)
(*              (ASan deflate, deflateInit2_'s whole call,           ): THE STATE'S ZALLOC (U's ZdInit2U, from the state's
   zalloc to the end): at the hook's entry, ZdInitHookA1.hook_stepA; denied -> A_di2F.adiA_s0 returns Z_MEM_ERROR
   (A_d2wStmt.d2w_postA's None branch, strm->msg still Z_NULL); granted -> A_di2F.adiA_sS (strm->state and the set-up
   stores), then ZdInitMidA4.after_wA. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState Deflate DeflInitLib DeflateApi2
  DeflateLz Trees.
Import -(notations) ZIface DeflateState DeflateLz Trees.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_diStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dikitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_di2F. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_d2wStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdEndA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdEndA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitLibA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitHookA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitMidA0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitOkA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitMidA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitMidA4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdInitModelU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdInitHookU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdEndWalkU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ab_addr := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr.
#[local] Abbreviation ab_size := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation WSx wb := (Z.shiftl 1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_wb9 wb)).
Local Notation HSx ml := (Z.shiftl 1 (ml + 7)).
Local Notation LBSx ml := (Z.shiftl 1 (ml + 6)).
Local Notation BITx d := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.aef_bit (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_sched32 d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.sched_ext (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg d))).

(** the model's log after the state's event (U's ZdInitLibU.di_rest) *)
Definition di_restA (bit : Z -> bool) (n ws hs lbs : Z) : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zev :=
  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitHookU.zev_of (bit (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 n)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 n) ws 2;
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitHookU.zev_of (bit (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 n)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 n) ws 2;
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitHookU.zev_of (bit (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 n)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 n) hs 2;
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitHookU.zev_of (bit (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 n)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 n) lbs 4]
  ++ (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.anyd bit n
      then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdEndWalkU.oZF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.ob (bit (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 n)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 n))
           ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdEndWalkU.oZF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.ob (bit (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 n)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 n))
           ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdEndWalkU.oZF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.ob (bit (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 n)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 n))
           ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdEndWalkU.oZF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.ob (bit (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 n)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 n)) ++ [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.ZF (Z.to_N n)]
      else []).

Lemma di_log_consA : forall bit n ws hs lbs,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.di_log bit n ws hs lbs
  = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitHookU.zev_of (bit n) n 1 5968 :: (if bit n then [] else di_restA bit n ws hs lbs).
Proof. intros bit n ws hs lbs. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.di_log, di_restA. destruct (bit n); reflexivity. Qed.

(** zlib 1.4 (                 ): the grant after deflateInit2_'s memset (A_diStmt.adi_zbody) reads 0 from byte 8
    on; so do the twin's strstart (172) and matches (5928), which the 1.4 deflateReset reads *)
Lemma zbody_bor0A : forall b a, length b = 5968%nat -> 8 <= a ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitCellU.bor (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adi_zbody b) a = 0.
Proof.
  intros b a L Ha. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitCellU.bor.
  destruct ((0 <=? a) && (a <? Z.of_nat (length (A_diStmt.adi_zbody b)))) eqn:E; [|reflexivity].
  unfold A_diStmt.adi_zbody. rewrite app_nth2 by (rewrite length_firstn, L; lia).
  rewrite nth_repeat. reflexivity.
Qed.

Lemma zbody_ss0A : forall b, length b = 5968%nat ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.init_u32 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitCellU.bor (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adi_zbody b)) 172 0 = 0.
Proof.
  intros b L. unfold ZIface.init_u32, ZIface.init_u16. rewrite !(zbody_bor0A b _ L) by lia. reflexivity.
Qed.

Lemma zbody_mt0A : forall b, length b = 5968%nat ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.init_u32 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitCellU.bor (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adi_zbody b)) 5928 0 = 0.
Proof.
  intros b L. unfold ZIface.init_u32, ZIface.init_u16. rewrite !(zbody_bor0A b _ L) by lia. reflexivity.
Qed.

Section StateHook.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  #[local] Abbreviation RP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.replayD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD (T:=OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt) (H:=OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj)).

  Theorem after_sA : forall (L : alayout) (RNG0 RNG1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (ps0 ps1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (LB LBL : list ablk3)
      (FK : list ablock) (m m1 : mem) (ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32)
      (lo sp pv level wb ml strat : Z) (j0 j8 j16 j24 j32 : list byte) (bz : ablk3)
      (y5 y6 y7 y10 y13 y14 y15 y16 y17 y18 y25 y28 y29 y30 y31 : word),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_bad level OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_DEFLATED wb ml strat = false ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_d2wStmt.D2W_TICKS < 2^31 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ids_ok (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lbl_relA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_sched32 d < 2^32 -> Forall (fun b => 0 <= b < 256) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg d) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adiA_geo sp lo pv -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adiA_fp RNG1 sp pv ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= lo -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= lo -> lo + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_d2wStmt.D2W_LO_A <= sp -> sp <= al_top L -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG0 lo (al_top L - lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok L RESV -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_ciA CI ->
    In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.A_HOOK_MRA]
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L) ->
    In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L) ->
    Forall (fun r => In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; r]
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_d2wStmt.D2W_FREE_RAS ->
    In bz LB -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr bz <= pv -> pv + 112 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr bz + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size bz ->
    (* past the checks and msg := NULL, at the state's zalloc call *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitMidA0.midA AI L RNG0 RNG1 ps0 ps1 LB LBL FK [] m m1 sp lo pv ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.aef_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_BLOCK OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_EXT m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_alloc_n d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adiA_frame sp m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j8) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j24) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz strat))
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_level level))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz ml)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz pv)) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m1 pv [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 48 (repeat (Z_to_bv 8 0) 48)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m1 (pv + 48) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adi_strm 0 0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fa_zalloc_hook OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fa_zfree_hook 0) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m1 (pv + 88) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 24 (repeat (Z_to_bv 8 0) 24)] ->
    (forall ds zr, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.di_res OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.G0 (BITx d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.cs_init (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.mkZCall [] 0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm0)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_wrap wb) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_wb9 wb) ml (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_level level) strat = (Some ds, zr) ->
                   forall t, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.ZtInvU.def_hdr_ok t (wb + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.WB_BIAS) ds) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG1
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD (RP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitHookU.zev_of (BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d) 1 5968
                  :: (if BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d) then []
                      else di_restA (BITx d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d) (WSx wb) (HSx ml) (LBSx ml))))
             (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify (fun d0 => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_alloc_n d0 (if BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)
                                                                       then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)
                                                                       else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d))))
                             (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.di_res OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.G0 (BITx d)
                                                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.cs_init (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.mkZCall [] 0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm0)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)
                                                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_wrap wb) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_wb9 wb) ml
                                                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_level level) strat)))
         d)
      ps1
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_d2wStmt.d2w_postA AI ra (wz sp) gp (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG0 d ps0 LB LBL FK lo
         pv wb m)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.A_DI_RA_S) (wz (sp - 176)) gp (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) y5 y6 y7 (wz (pv + 48)) (wz (pv + 64)) y10
               (wz 1) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.DI_SIZE) y13 y14 y15 y16 y17
               y18 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.DI_SIZE) (wz (pv + 80)) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 80))) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_wrap wb))
               (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_wb9 wb)) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 64))) y25 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 48))) y28 y29 y30 y31)
          FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.A_FA_ZALLOC) fc None m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros L RNG0 RNG1 d ps0 ps1 LB LBL FK m m1 ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc lo sp pv level wb ml
      strat j0 j8 j16 j24 j32 bz y5 y6 y7 y10 y13 y14 y15 y16 y17 y18 y25 y28 y29 y30 y31
      DB AN0 AN1 IDS LREL SCH CFGd GEO FP LOA LOH LOS SPT FRM0 FSTK FIMGS RV HCI U2 U1 TRS IZ Z1 Z2 MID AEF1 FR1 ZS0 ZSW
      ZS88 DHO.
    unfold A_d2wStmt.D2W_TICKS, A_d2wStmt.D2W_STACK_A, A_d2wStmt.D2W_LO_A,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK in *.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    destruct (ZdInitLibA.tk_valsA (d_alloc_n d) AN0 ltac:(lia)) as (TK1 & TK2 & TK3 & TK4 & TK5).
    pose proof GEO as (GL1 & SP16 & SP47 & GHL & PV0 & PV8 & PVR & PVS & PVI & LOI).
    set (n := d_alloc_n d) in *.
    destruct (A_dikitF.adi_ok_facts level wb ml strat DB) as (MLR & STR & LVR & DWR & WBL & _).
    assert (WRR : 0 <= Deflate.di_wrap wb <= 2)
      by (unfold Deflate.di_wrap; destruct (wb <? 0); [|destruct (15 <? wb)]; lia).
    change (id (pv + 112 <= lo \/ sp <= pv)) in PVS.
    pose proof MID as (HP1 & SO1 & LE1 & MI1 & RT1 & ST1 & SZ1 & CFG1 & SHE1 & SHZ1 & KEEP1).
    set (LH1 := map to_ablock ([] ++ LB ++ LBL) ++ FK) in *.
    assert (BZ : In (to_ablock bz) LH1)
      by (unfold LH1; apply in_or_app; left; apply in_map; cbn [app]; apply in_or_app; left; exact IZ).
    assert (USP : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
    (* ===== the state's zalloc: the hook step ===== *)
    unfold A_diStmt.adiA_frame in FR1.
    match type of FR1 with rw_cells _ _ _ ?FC =>
      pose (CL := [(sp - 176, FC); (pv, [CB 48 (repeat (Z_to_bv 8 0) 48)]);
                   (pv + 48, A_diStmt.adi_strm 0 0 AddrAU.f_fa_zalloc_hook AddrAU.f_fa_zfree_hook 0);
                   (pv + 88, [CB 24 (repeat (Z_to_bv 8 0) 24)])]) end.
    assert (FCL : Forall (fun c => rw_cells psegs m1 (fst c) (snd c)
                                   /\ ((exists blk, In blk LH1 /\ ab_addr blk <= fst c
                                                    /\ fst c + Z.of_nat (cells_size (snd c)) <= ab_addr blk + ab_size blk)
                                       \/ (sp - 176 <= fst c /\ fst c + Z.of_nat (cells_size (snd c)) <= 2^47))) CL).
    { unfold CL. destruct bz as [[pz Az] nz]. unfold ab3_addr, ab3_size in Z1, Z2. cbn [fst snd] in Z1, Z2.
      apply Forall_cons; [split; [exact FR1| right; cbn; lia]|].
      apply Forall_cons; [split; [exact ZS0| left; exists (to_ablock (pz, Az, nz)); split; [exact BZ| cbn; lia]]|].
      apply Forall_cons; [split; [exact ZSW| left; exists (to_ablock (pz, Az, nz)); split; [exact BZ| cbn; lia]]|].
      apply Forall_cons; [split; [exact ZS88| left; exists (to_ablock (pz, Az, nz)); split; [exact BZ| cbn; lia]]|].
      apply Forall_nil. }
    eapply (ZdInitHookA1.hook_stepA AI RESV n L RNG1 d ps1 LH1 m1) with (CL := CL) (SH := [(pv, 112)]).
    - exact HP1.
    - exact RV.
    - exact HCI.
    - exact MI1.
    - exact ST1.
    - exact LOA.
    - unfold A_hookStmt.HOOK_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK. lia.
    - clear - SP16. Z.div_mod_to_equations. lia.
    - lia.
    - exact U2.
    - exact U1.
    - exact RT1.
    - exact AEF1.
    - exact SCH.
    - lia.
    - exact CFGd.
    - lia.
    - unfold A_diStmt.DI_SIZE. lia.
    - unfold A_hookStmt.HOOK_HDR_A, A_diStmt.DI_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AREQMAX. lia.
    - exact (ITreeAU2.rng_fp_le _ _ _ _ LE1 FSTK).
    - exact (proj1 FP).
    - exact FCL.
    - apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. split; [exact SHZ1|].
      destruct bz as [[pz Az] nz]. unfold ab3_addr, ab3_size in Z1, Z2. cbn [fst snd] in Z1, Z2.
      split; [exists pz, Az, nz; split; [exact BZ| lia]|]. split; [lia| split; [exact PV8| lia]].
    - (* ===== the state's outcome ===== *)
      intros og ps2 RNG2 m2 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 BOS LE12 HP2 SO2 OBS AEF2 MI2 ST2 RT2 HPR FCL2 FSH2.
      pose proof (ZdInitMidA0.inv_hookA AI L RNG0 RNG1 RNG2 ps0 ps1 ps2 LB LBL FK []
                    (ZdInitLibA.onlA og (req_fa 1 A_diStmt.DI_SIZE)) m m1 m2 sp lo pv bz MID HP2 SO2 LE12 MI2 RT2 ST2 HPR
                    IZ Z1 Z2 PV8 ltac:(lia) LOA ltac:(lia) SP47 SP16) as MID2.
      unfold CL in FCL2.
      apply Forall_cons_iff in FCL2 as [FR2 FCa]. apply Forall_cons_iff in FCa as [ZS0_2 FCa].
      apply Forall_cons_iff in FCa as [ZSW2 FCa]. apply Forall_cons_iff in FCa as [ZS88_2 _].
      apply Forall_cons_iff in FSH2 as [SHZ2 _]. cbn [fst snd] in FR2, ZS0_2, ZSW2, ZS88_2, SHZ2.
      assert (FP2 : A_diStmt.adiA_fp RNG2 sp pv).
      { destruct FP as (F1 & F2 & F3 & F4).
        exact (conj (ITreeAU2.rng_fp_le _ _ _ _ LE12 F1) (conj (ITreeAU2.rng_fp_le _ _ _ _ LE12 F2)
                 (conj (ITreeAU2.rng_fp_le _ _ _ _ LE12 F3) (ITreeAU2.rng_fp_le _ _ _ _ LE12 F4)))). }
      rewrite (ret_pc_even A_diStmt.A_DI_RA_S) by (unfold A_diStmt.A_DI_RA_S; lia).
      destruct og as [[[p0 A0] body0]|].
      + (* ===== granted: the set-up stores, then the window ===== *)
        assert (B0 : BITx d n = false) by (rewrite <- BOS; reflexivity).
        rewrite B0.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p0 A0
                      (req_fa 1 A_diStmt.DI_SIZE) HP2 (or_introl eq_refl))
          as (NB & (ABK & N0 & ATP & A16) & R1 & R2 & ASH & WRA & CHK & RRG).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in ABK.
        unfold req_fa, A_diStmt.DI_SIZE in ABK, ATP, R1, R2, ASH, N0.
        (* the state's block and the z_stream's are apart *)
        assert (APV : pv + 112 <= A0 + 32 \/ A0 + 32 + 5968 <= pv).
        { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP2) as ND.
          apply NoDup_cons_iff in ND as [NI _].
          assert (NE : to_ablock (p0, A0, req_fa 1 A_diStmt.DI_SIZE) <> to_ablock bz) by (intros E; apply NI; rewrite E; exact BZ).
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP2
                        (or_introl eq_refl) (or_intror BZ) NE) as DJ.
          destruct bz as [[pz Az] nz]. unfold ab3_addr, ab3_size in Z1, Z2. cbn [fst snd] in Z1, Z2.
          unfold to_ablock, req_fa, A_diStmt.DI_SIZE in DJ. cbn in DJ. lia. }
        assert (SGEO2 : A_diStmt.adiA_sgeo sp lo pv (A0 + 32)).
        { unfold A_diStmt.adiA_sgeo, A_diStmt.DI_SIZE, amem_rng, SHB, HIGHMEM_LO.
          refine (conj _ (conj _ (conj _ (conj _ (conj APV _))))); [lia| clear - A16; Z.div_mod_to_equations; lia
                                                                   | lia| left; lia| lia]. }
        assert (SFP2 : A_diStmt.adiA_sfp RNG2 (A0 + 32)).
        { unfold A_diStmt.adiA_sfp, A_diStmt.DI_SIZE. split.
          - eapply rng_sub; [exact R1| lia| lia].
          - eapply rng_sub; [exact R2| |];
              unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen,
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, shadow_of, SHB;
              rewrite !Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia. }
        assert (SHS2 : shz0 psegs m2 (A0 + 32) 5968).
        { apply (ZdEndA2.shz0_of_ablockA m2 A0 (32 + 1 * 5968) (A0 + 32) 5968 ASH); try lia; clear - A16; Z.div_mod_to_equations; lia. }
        destruct OBS as [BODY LEN0].
        (* zlib 1.4 (                 ): what the state's __asan_memset needs: its stack window below the frame
           and the grant's shadow window *)
        pose proof MID2 as (_ & _ & LE2 & _ & _ & _ & SZ2 & _).
        pose proof LOH as LOH'. unfold HIGHMEM_LO in LOH'.
        assert (MGEO : A_diStmt.adiA_mgeo sp lo)
          by (unfold A_diStmt.adiA_mgeo, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; lia).
        destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_factsK AI L RNG2 (psa_m ps2) _ m2 p0 A0
                    (req_fa 1 A_diStmt.DI_SIZE) (A0 + 32) A_diStmt.DI_SIZE HP2 (or_introl eq_refl)
                    ltac:(lia) ltac:(unfold req_fa, A_diStmt.DI_SIZE; lia) ltac:(unfold A_diStmt.DI_SIZE; lia))
          as (_ & AWS2 & _ & WSS2).
        assert (MFP2 : A_diStmt.adiA_mfp RNG2 sp (A0 + 32)).
        { unfold A_diStmt.adiA_mfp, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK. split; [| exact WSS2].
          eapply ITreeAU2.rng_fp_le; [exact LE2|]. eapply rng_sub; [exact FSTK| lia| lia]. }
        assert (SSK2 : stk_shz0 psegs m2 (sp - 176) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK).
        { unfold stk_shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *.
          apply (ShadowKitA.shz0_sub psegs m2 (sp - 8192) 8192); [lia| lia| lia| lia| lia| exact SZ2]. }
        apply A_zallocA.implMDA_prefix.
        eapply (A_di2F.adiA_sS_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.AsanCalleeR6a.asan_memset_run6aR_ok
                  RNG2 FR fc sp lo pv (A0 + 32) _ m2 0 AddrAU.f_fa_zalloc_hook AddrAU.f_fa_zfree_hook 0
                  (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml strat (Deflate.di_level level) body0 j0 j8 j16 j24 j32
                  ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
          [exact GEO| exact FP2| exact SGEO2| exact SFP2| exact MGEO| exact MFP2| exact ST2| exact MI2| exact RT2
          | exact SSK2| exact FR2| exact ZSW2| exact SHZ2| exact BODY| exact LEN0| exact SHS2| exact AWS2
          | lia| lia| reflexivity| lia| exact WRR
          | unfold Deflate.di_wb9; destruct (Z.eqb_spec (Deflate.di_wb wb) 8); lia| exact MLR| ].
        intros m3 a4 t0' t1' t2' a7' t3' t4' t5' t6' MU3s WM3 MI3 RT3 ST3 SSK3 FR3 ZSW3 SHZ3 DS3 SHS3.
        (* the stack window's shadow is zero before and after: drop it from the write set *)
        assert (MU3 : munch [(sp - 176 - 4096, sp); (pv + 56, pv + 64); (A0 + 32, A0 + 32 + A_diStmt.DI_SIZE)] m2 m3).
        { unfold stk_shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in SSK2, SSK3, MU3s.
          assert (H0 : 0 <= sp - 128 - 48 - 4096) by lia.
          destruct (A_drk2F.win_nshz (sp - 128) ltac:(clear - SP16; Z.div_mod_to_equations; lia) H0) as (NW & EW).
          replace (sp - 128 - 48 - 4096) with (sp - 176 - 4096) in NW, EW by lia.
          replace (sp - 128 - 48) with (sp - 176) in EW by lia.
          apply (ZdLiftKitA.munch_drop_shA _ m2 m3 (sp - 176 - 4096) 4096); [| exact SSK2| exact SSK3| lia| lia| lia].
          eapply munch_weaken; [| exact MU3s]. intros x Hx.
          unfold ZdLiftKitA.sh_ivl in Hx. rewrite NW in Hx. rewrite EW.
          cbn [app outside] in Hx |- *. destruct Hx as (H1 & H2 & H3 & H4 & _). repeat split; assumption. }
        apply evtF_done.
        assert (INS : In (p0, A0, req_fa 1 A_diStmt.DI_SIZE) (ZdInitLibA.onlA (Some (p0, A0, body0)) (req_fa 1 A_diStmt.DI_SIZE) ++ []))
          by (left; reflexivity).
        assert (FW3 : Forall (fun iv => (exists p A k, In (p, A, k) (ZdInitLibA.onlA (Some (p0, A0, body0))
                                                                       (req_fa 1 A_diStmt.DI_SIZE) ++ [])
                                                       /\ A <= fst iv /\ snd iv <= A + k)
                                        \/ (pv <= fst iv /\ snd iv <= pv + 112) \/ (lo <= fst iv /\ snd iv <= sp))
                         [(sp - 176 - 4096, sp); (pv + 56, pv + 64); (A0 + 32, A0 + 32 + A_diStmt.DI_SIZE)]).
        { apply Forall_cons; [right; right; cbn [fst snd]; lia|].
          apply Forall_cons; [right; left; cbn [fst snd]; lia|].
          apply Forall_cons; [left; exists p0, A0, (req_fa 1 A_diStmt.DI_SIZE); split; [exact INS|];
                              unfold req_fa, A_diStmt.DI_SIZE; cbn [fst snd]; lia|].
          apply Forall_nil. }
        pose proof (ZdInitMidA0.inv_munchA AI L RNG0 RNG2 ps0 ps2 LB LBL FK _ m m2 m3 sp lo pv bz _ MID2 MU3 WM3 MI3 RT3
                      ST3 FW3 IZ Z1 Z2 PVR ltac:(lia) LOA LOH ltac:(lia) SP47) as MID3.
        assert (AEF2' : aef_cells psegs PAEF_BLOCK PAEF_EXT m2 (sd_alloc_n d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 n))) by exact AEF2.
        assert (AEF3 : aef_cells psegs PAEF_BLOCK PAEF_EXT m3 (sd_alloc_n d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 n))).
        { apply (ZdInitOkA2.aef_cells_munchI _ m2 m3 _ AEF2' MU3 WM3).
          intros X k HX. unfold PAEF_BLOCK, PAEF_EXT in HX. unfold A_diStmt.DI_SIZE. cbn [disjoint_from].
          repeat split; try exact I; lia. }
        pose proof (rw_cells_transport psegs _ m2 m3 _ _ ZS0_2 MU3 WM3
                      ltac:(cbn [disjoint_from cells_size csize]; unfold id in PVS; unfold A_diStmt.DI_SIZE;
                            repeat split; try exact I; lia)) as ZS0_3.
        pose proof (rw_cells_transport psegs _ m2 m3 _ _ ZS88_2 MU3 WM3
                      ltac:(cbn [disjoint_from cells_size csize]; unfold id in PVS; unfold A_diStmt.DI_SIZE;
                            repeat split; try exact I; lia)) as ZS88_3.
        exact (ZdInitMidA4.after_wA AI RESV L RNG0 RNG2 d ps0 ps2 LB LBL FK m m3 ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
                 s11 FR fc lo sp pv level wb ml strat p0 A0 (A_diStmt.adi_zbody body0) j0 j24 bz _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                 DB B0 AN0 AN1 IDS LREL SCH CFGd GEO FP2 SGEO2 SFP2 LOA LOH LOS SPT FRM0 FSTK FIMGS RV HCI U2 U1 TRS
                 IZ Z1 Z2 MID3 AEF3 FR3 ZS0_3 ZSW3 ZS88_3 DS3 (A_dikitF.adi_zbody_len body0 LEN0)
                 (zbody_ss0A body0 LEN0) (zbody_mt0A body0 LEN0) SHS3 DHO).
      + (* ===== denied: Z_MEM_ERROR, nothing granted ===== *)
        assert (B0 : BITx d n = true) by (rewrite <- BOS; reflexivity).
        rewrite B0. cbn [replayD]. apply A_hookF.implMDA_ret_then. apply A_zallocA.implMDA_modify_ret.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.di_res. rewrite B0.
        eapply (A_di2F.adiA_s0_ok RNG2 FR fc sp lo pv _ m2 j0 j8 j16 j24 j32 _ _ _ _ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
                  s11); [exact GEO| exact FP2| exact ST2| exact MI2| exact FR2| ].
        intros ST3.
        pose proof MID2 as (HP2' & SO2' & LE2 & _ & _ & _ & SZ2 & _ & _ & _ & KEEP2).
        unfold A_d2wStmt.d2w_postA. cbv beta iota zeta. unfold A_d2wStmt.D2W_TICKS, A_d2wStmt.D2W_STACK_A.
        rewrite USP.
        split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_of_le _ _ _ LE2)|].   (* release path *)
        do 14 eexists. exists FR, fc, m2, (@nil (N * (aptrA * Z))), (@nil ablk3).
        split; [reflexivity|].
        split; [exact FRM0|].
        split; [reflexivity|].
        split; [cbn [d_alloc_n sd_alloc_n]; rewrite TK1; change (d_alloc_n d) with n; lia|].
        split; [intros b []|]. split; [constructor|]. split; [exact I|].
        split; [exact HP2'|].
        split; [exact SO2'|].
        split; [exact AEF2|].
        split; [exact MI2|]. split; [exact RT2|]. split; [exact ST3|]. split; [exact SZ2|].
        split; [exact KEEP2|].
        split; [cbn [zr_rc zret_of_cs]; cbv [Z_MEM_ERROR]; lia|].
        split; [cbn [zr_rc zret_of_cs]; cbv [Z_MEM_ERROR Z_OK]; lia|].
        split; [reflexivity|]. split; [reflexivity|].
        split; [exists 0; split; [left; split; reflexivity| exact (ZdInitLibA.cells_takeA m2 _ _ 1 _ ZSW2 eq_refl)]|].
        left; reflexivity.
  Qed.
End StateHook.
