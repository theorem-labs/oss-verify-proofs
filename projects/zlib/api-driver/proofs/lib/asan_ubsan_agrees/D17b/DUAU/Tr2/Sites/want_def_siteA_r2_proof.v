(*                      (             ;                     , sites/au/want_def_siteA_r2.TAKEN;            's scope of       ;
   api r2         , ASAN+UBSAN pin             82286177, lps         ): THE PROOF of the AU site sites/au/want_def_siteA_r2
   EDITION 3 (         ,         , additive over ed.2         ; module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.
   want_def_siteA_r2) at the library representation LibRepA.librepA, the instance the arms run at, as 11-15's A_wdsiteAW
   proved A_wdsiteS.want_def_siteA_stmt: want_def_siteA_r2_proof3 proves ed.3's stmt3 (hn's shadow byte in the post), and
   want_def_siteA_r2_proof ed.2's stmt through the statement's own lemma stmt3_to_stmt.
   The proof is the route kit D17b/DUAU/Tr2/Sp/A_wdsiteAW.want_def_siteA (the 11-15 proof re-stated to edition 3: see its
   header), over A_wdsegA/AW, A_wdwalkA/AW, A_wdsiteA and the shared hn-slot kit A_hnslotA. The Section hypotheses below are
   A_wdsiteAW's, which are 11-15 A_wdsiteAW's (the instance's laws, the image ranges, the callee contracts deflateInit2_ /
   dsl_note / dsl_hput), with two r2 changes: NOTE_L is the placed AU note site Sites.note_siteA_r2 (11-15 A_nsiteS, renames
   only), and NEWS is          's AU new_stream site Sites.new_stream_siteA_r2 (11-15: the kit lemma
   A_newstreamSA.new_stream_siteA). Symbol + offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA RTlsA ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require RelroLawsA A_hputLS A_nsiteSo.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_i2wStmt A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_d2wStmt ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require note_siteA_r2 new_stream_siteA_r2.
(* the statement:          's edition 3          (additive over ed.2         ), placed by        in l0bo *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require want_def_siteA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_wdsiteAW.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

Section WantDefSiteAProof.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable srep_defA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : mem -> zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  #[local] Abbreviation LIB := (librepA srep_defA srep_infA trepA tfpA).
  #[local] Abbreviation LIBP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputLS.librepPendA srep_defA srep_infA trepA tfpA).
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation ZKD := (zkillD_def (amallocD RESV) afreeD).
  #[local] Abbreviation ZKI := (zkillD_inf (amallocD RESV) afreeD).

  (** A_wdsiteAW's Section hypotheses, verbatim, those its want_def_siteA uses (About: all but PFRAME / PVM) *)
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  Hypothesis LAWS : lib_lawsA LIB hp.
  Hypothesis REPL : rep_lawsA srep_defA srep_infA trepA tfpA.
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrAU.d___stack_chk_guard /\ AddrAU.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrAU.d_ofl_lock /\ (addr! (AddrAU.d_stdin__buf + 0x20)) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrAU.seg0_lo /\ (AddrAU.seg0_hi + 0x1000) <= snd iv.
  Hypothesis D2W : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_d2wStmt.deflateInit2_stmtA AI RESV.
  Hypothesis SREP_D : forall m L HA pv z ds,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA m L HA pv z ds -> srep_defA m L HA pv z ds.
  Hypothesis NOTE_L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_siteA_r2_stmt LIB hp AI glob_shzA.
  Hypothesis NEWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.new_stream_siteA_r2.new_stream_siteA_r2_stmt RESV LIB hp AI glob_shzA.
  Hypothesis NOTE_PO : forall o pv n nb,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_nsiteSo.note_siteAo_stmt (LIBP o pv n nb) hp AI glob_shzA.
  Hypothesis HPUTL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputLS.hput_siteLA_stmt srep_defA srep_infA trepA tfpA
                       hp AI glob_shzA ZKD ZKI.
  Hypothesis PINTRO : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputLS.PEND_INTRO_A srep_defA srep_infA trepA tfpA.
  (* A_wdsiteAW's PFRAME / PVM (A_hputLS.PEND_FRAME_A / PEND_VM_A) are not declared here: the route does not use them, so
     they were never premises of the closed theorems (                    no reader should take them as obligations) *)
  Hypothesis HOOK_CI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_ciA CI.
  Hypothesis VERS : forall m, mem_inv psegs m -> glob_shzA m ->
    bytes_at psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A [Z_to_bv 8 49]
    /\ exists vk, u8ro psegs m (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A) [Z_to_bv 8 vk]
                  /\ addr_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A vk /\ 0 <= vk < 256.

  (** ED.3 (with hn's shadow byte in the post), proved by the route kit *)
  Theorem want_def_siteA_r2_proof3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.want_def_siteA_r2_stmt3 RESV LIB hp AI glob_shzA.
  Proof.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsiteAW.want_def_siteA.
    all: assumption.
  Qed.

  (** ED.2, by the statement's own lemma stmt3 -> stmt *)
  Theorem want_def_siteA_r2_proof : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.want_def_siteA_r2_stmt RESV LIB hp AI glob_shzA.
  Proof.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.want_def_siteA_r2_stmt3_to_stmt.
    exact want_def_siteA_r2_proof3.
  Qed.
End WantDefSiteAProof.
