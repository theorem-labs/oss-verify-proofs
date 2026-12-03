(*                                SITE AsanLawsA_r2, AU edition (                          ;         R3 /     /     one home;
   AU_C_COMPOSE is            's). Module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2. The AU (ASan+UBSan,
   pin 82286177) twin of                                   (           ; edition 1          + edition 2): the laws of the
   ASan layer that 11-15 spine fragments and arm tops took as Section hypotheses, each a closed Prop over the AU rows'
   Section Variables (AI, glob_shzA), in the 11-15 form, over the r2 DUAU vocabulary (CI := AMalloc_iface.aci AI).
   The composition (AU_C_COMPOSE) discharges them once for the instance. Fields (1)-(9) are the ASan edition's, word for
   word apart from module paths (D17b.DUA -> D17b.DUAU, AddrA -> AddrAU, DAImg -> DAUImg):
   (1) stack_free_lawA_r2 = 11-15 Both/DUA/Sp/A_fr_X.v:74 (SFREE), __asan_stack_free_5's contract;
   (2) fake_flag_lawA_r2 = A_fr_X.v:75 (FFL);
   (3) gs_frame_lawA_r2 = A_fr_X.v:77- (GS_FRAME) = A1_headA.v:115- = A21A.v (GS_FRAME): ONE definition (   ); arms' GS_ACI;
   (4) aci_file_lawA_r2 / (5) aci_buf_lawA_r2 = A21A.v:91-92 (ACI_FILE / ACI_BUF): StdioFilesA.RSTDOUT (232 bytes),
       RSTDOUT_BUF (1024 bytes);
   (6) aci_rseg_lawA_r2 = A1_headA.v:129 (ACI_RSEG, 11-15 literals         /        ): AU [img_lo, seg1_lo + 0x1000), the
       R segment and the first text page, which nothing writes (AU seg0_hi = seg1_lo; the ASan ADslRanges R row's spelling);
   (7) aci_bufh_lawA_r2 = A1_headA.v:128 (ACI_BUFH, 11-15 literals          /          = ofl_lock .. stdin.c buf + 0x20,
                  e8): AU d_ofl_lock .. d_stdin__buf + 0x20 (AU order ofl_lock < stdout buf < stdin buf, as 11-15);
   (8) aci_dslc_lawA_r2 = A1_headA.v:122 (ACI_DSLC): dsl.c's statics, ArmStmtA.A_DSLC_LO .. A_DSLC_HI;
   (9) aci_errno_lawA_r2 = A1_headA.v:123 (ACI_ERRNO): the errno cell RTlsA.RERRNO_A, 4 bytes.
   AU addition (fields only appended after the ASan nine):
   (10) rt_slots_lawA_r2 = Both/DUA/Sp/A_infoA.v:375 (RTSL): the interceptors' runtime slots (D6A/CalleeI6a.rt_real_slots)
        hold in every heap state of the instance.
   EDITION 2 (                             ,            's frag R list; fields only APPENDED, edition 1         's ten
   unchanged):
   (11) gs_spine_lawA_r2 = Both/DUA/Sp/A_fr_R.v:67 (GS_SPINE): glob_shzA gives the spine's glob_shzS and shw over dsl.c's
        statics;
   (12) aci_auxv_lawA_r2 = A_fr_R.v:72 (ACI_AUXV): the auxv cell DAUImg.RAUXV_CELL (__libc + 0x8), 8 bytes;
   (13) aci_ssp_lawA_r2 = A_endA.v:142 = PenvKeepA.v:47 (ACI_SSP): __stack_chk_guard, 8 bytes.
   Also in edition 2: (6)'s spelling is now the placed AU GlobShzA / PenvKeepA one, [AddrAU.seg0_lo, AddrAU.seg0_hi + 0x1000)
   (edition 1 wrote img_lo / addr! (seg1_lo + 0x1000): the same value, but addr! makes a literal, so a rewrite-level match
   with the placed kits failed;          's finding). (7) already had the placed PenvKeepA spelling.
   Not here: A_infoA's GS_STR (it names arm 0's ZSTRS_A list:          's row states it); the librep / hp laws (lr_frame /
   lr_vm / LR_HP_NONE: librep and hp stay free,             ); RelroLawsA's got_std_lawA / stdc_lawA (ACI_GOTSTD /
   ACI_STDC: closed image facts with their own placed home,              ; take them from there); A_fr_R's PENV_ZK (a
   lemma:            's Sp/A_ksiteA.penvA_m_zkeepA).
   Use as ONE Section hypothesis  LAWS : asan_lawsA_r2 AI glob_shzA. Addresses by AddrAU name only. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StdioFilesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameFreeOccA CalleeI6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require SpineStmtA ShadowWrA.   (* edition 2: glob_shzS, shw *)
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Section AsanLaws.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).

  (** (1) __asan_stack_free_5 (A_fr_X.v:74) *)
  Definition stack_free_lawA_r2 : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameFreeOccA.stack_free_occ6a
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI) 5.

  (** (2) the fake frame's flag (A_fr_X.v:75) *)
  Definition fake_flag_lawA_r2 : Prop := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.FrameFlagA.fake_flag_a AI.

  (** (3) the image globals' shadow is kept when no client image range's shadow byte changes or loses its view
      (A_fr_X.v:77- = A1_headA.v:115- = A21A.v GS_FRAME) *)
  Definition gs_frame_lawA_r2 : Prop :=
    forall m m', glob_shzA m ->
      (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a ->
         m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
         /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
      glob_shzA m'.

  (** (4) - (7) the client image ranges (A21A.v:91-92, A1_headA.v:128-129) *)
  Definition aci_file_lawA_r2 : Prop := exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Definition aci_buf_lawA_r2 : Prop := exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Definition aci_rseg_lawA_r2 : Prop :=
    exists iv, In iv CI /\ fst iv <= AddrAU.seg0_lo /\ (AddrAU.seg0_hi + 0x1000) <= snd iv.
  Definition aci_bufh_lawA_r2 : Prop :=
    exists iv, In iv CI /\ fst iv <= AddrAU.d_ofl_lock /\ addr! (AddrAU.d_stdin__buf + 0x20) <= snd iv.
  (** (8) dsl.c's statics, (9) the errno cell (A1_headA.v:122-123) *)
  Definition aci_dslc_lawA_r2 : Prop :=
    exists iv, In iv CI /\ fst iv <= ArmStmtA.A_DSLC_LO /\ ArmStmtA.A_DSLC_HI <= snd iv.
  Definition aci_errno_lawA_r2 : Prop :=
    exists iv, In iv CI /\ fst iv <= RTlsA.RERRNO_A /\ RTlsA.RERRNO_A + 4 <= snd iv.

  (** (10) AU: the interceptors' runtime slots in every heap state of the instance (A_infoA.v:375, RTSL) *)
  Definition rt_slots_lawA_r2 : Prop :=
    forall L RNG st LB m, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeI6a.rt_real_slots m.

  (** edition 2: (11) the spine's view of the globals' shadow and dsl.c's statics (A_fr_R.v:67, GS_SPINE) *)
  Definition gs_spine_lawA_r2 : Prop :=
    forall m, glob_shzA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.SpineStmtA.glob_shzS m
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw psegs m ArmStmtA.A_DSLC_LO (ArmStmtA.A_DSLC_HI - ArmStmtA.A_DSLC_LO).
  (** edition 2: (12) the auxv cell (A_fr_R.v:72, ACI_AUXV) *)
  Definition aci_auxv_lawA_r2 : Prop :=
    exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  (** edition 2: (13) the stack guard cell (A_endA.v:142 = PenvKeepA.v:47, ACI_SSP; the placed AU PenvKeepA's spelling) *)
  Definition aci_ssp_lawA_r2 : Prop :=
    exists iv, In iv CI /\ fst iv <= AddrAU.d___stack_chk_guard /\ AddrAU.d___stack_chk_guard + 8 <= snd iv.

  Record asan_lawsA_r2 : Prop := mkAsanLawsA_r2 {
    al_stack_free : stack_free_lawA_r2;
    al_fake_flag : fake_flag_lawA_r2;
    al_gs_frame : gs_frame_lawA_r2;
    al_aci_file : aci_file_lawA_r2;
    al_aci_buf : aci_buf_lawA_r2;
    al_aci_rseg : aci_rseg_lawA_r2;
    al_aci_bufh : aci_bufh_lawA_r2;
    al_aci_dslc : aci_dslc_lawA_r2;
    al_aci_errno : aci_errno_lawA_r2;
    al_rt_slots : rt_slots_lawA_r2;
    al_gs_spine : gs_spine_lawA_r2;
    al_aci_auxv : aci_auxv_lawA_r2;
    al_aci_ssp : aci_ssp_lawA_r2 }.
End AsanLaws.
