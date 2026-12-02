(*                         SITE AsanLawsA_r2 (        R3 /     /     one home;           's word       , its message         ,
   and                ;         's list       ). Module OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.
   Laws of the ASan layer that 11-15 spine fragments and arm tops took as Section hypotheses; the composition discharges
   them once for the instance (               C2 / C3; the client image ranges from AsanW/ADslRanges.drv_img_ranges). Each
   is a closed Prop over the A_ rows' Section Variables (here AI and glob_shzA), in the 11-15 form, restated over the r2
   DUA vocabulary (paths by       's map; CI := AMalloc_iface.aci AI):
   (1) stack_free_lawA_r2 =         D17b/DUA/Sp/A_fr_X.v:60 (SFREE : D17b/D6A/FrameFreeOccA.stack_free_occ6a AHEAPa 5), the
       __asan_stack_free_5 contract; r2                                (placed in      );
   (2) fake_flag_lawA_r2 = A_fr_X.v:61 (FFL : D17b/DUA/FrameFlagA.fake_flag_a AI); r2 D17b/DUA/Tr2/FrameFlagA (law only; the
       instance is C2's FrameFlagA.fake_flag_AI_of);
   (3) gs_frame_lawA_r2 = A_fr_X.v:63-67 (GS_FRAME) = D17b/DUA/Sp/ASpMach.v:169-173 (arm_machA's field gs_frameA)
       = D17b/DUA/Sp/A_endA.v:118-122 (GS_ACI, arm 5's): the same Prop word for word; ONE definition (   ), the arms'
       GS_ACI is al_gs_frame;
   (4) aci_file_lawA_r2 = A_endA.v:123 / A1_headA.v:88 (ACI_FILE), the stdout FILE (StdioFilesA.RSTDOUT, 232 bytes);
   (5) aci_buf_lawA_r2 = A_endA.v:124 / A1_headA.v:89 (ACI_BUF), the stdout buffer (StdioFilesA.RSTDOUT_BUF, 1024 bytes);
   (6) aci_rseg_lawA_r2 = A1_headA.v:97 (ACI_RSEG): 11-15 the literals of img_lo and seg1_lo + 0x1000; r2 the R row of
       ADslRanges (AddrA.img_lo .. seg1_lo + 0x1000);
   (7) aci_bufh_lawA_r2 = A1_headA.v:96 (ACI_BUFH): 11-15 the literals of d_ofl_lock and d_stdin__buf + 0x20 (checked
       against the 11-15 AddrA by value); r2 the same objects, inside ADslRanges' last row (ofl_lock .. stdin buf + 0x38).
   EDITION 2 (      ,           's word       ; fields only APPENDED, edition 1         's seven unchanged):
   (8) aci_dslc_lawA_r2 = A1_headA.v:90 (ACI_DSLC), dsl.c's statics (ArmStmtA.A_DSLC_LO .. A_DSLC_HI);
   (9) aci_errno_lawA_r2 = A1_headA.v:91 (ACI_ERRNO), the errno cell (RTlsA.RERRNO_A, 4 bytes).
   EDITION 3 (      ,           's        RA-2: every A arm top takes RL : LibRepA.rep_lawsA plus LAWS only; fields only
   APPENDED, edition 2         's nine unchanged), the rest of the 11-15 tops' image-range hypotheses:
   (10) aci_gotstd_lawA_r2 = A1_headA.v:92 (ACI_GOTSTD : RelroLawsA.got_std_lawA, r2 D17b/DUA/Tr2/Sp/RelroLawsA);
   (11) aci_stdc_lawA_r2 = A1_headA.v:93 (ACI_STDC : RelroLawsA.stdc_lawA). These two name neither AI nor glob_shzA (closed
        image facts; RelroLawsA's header: DUA/Sp/RelroCellsA proves both); they are here so that a top takes ONE LAWS;
   (12) aci_auxv_lawA_r2 = A1_headA.v:94 (ACI_AUXV), the auxv cell (DAImg.RAUXV_CELL = __libc + 8, 8 bytes; inside
        ADslRanges' __libc row);
   (13) aci_ssp_lawA_r2 = A1_headA.v:95 (ACI_SSP): 11-15 the literal of d___stack_chk_guard (checked against the 11-15
        AddrA by value); r2 AddrA.d___stack_chk_guard, 8 bytes (ADslRanges' __stack_chk_guard row).
   Use as ONE Section hypothesis  LAWS : asan_lawsA_r2 AI glob_shzA. Addresses by AddrA name only. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StdioFilesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameFreeOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmStmtA RTlsA.   (* edition 2: A_DSLC_LO / A_DSLC_HI, RERRNO_A *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require RelroLawsA.   (* edition 3: got_std_lawA, stdc_lawA *)
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Section AsanLaws.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).

  (** (1) __asan_stack_free_5 (A_fr_X.v:60) *)
  Definition stack_free_lawA_r2 : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameFreeOccA.stack_free_occ6a
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI) 5.

  (** (2) the fake frame's flag (A_fr_X.v:61) *)
  Definition fake_flag_lawA_r2 : Prop := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.FrameFlagA.fake_flag_a AI.

  (** (3) the image globals' shadow is kept when no client image range's shadow byte changes or loses its view
      (A_fr_X.v:63-67 = ASpMach.v:169-173 = A_endA.v:118-122) *)
  Definition gs_frame_lawA_r2 : Prop :=
    forall m m', glob_shzA m ->
      (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
         m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
         /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
      glob_shzA m'.

  (** (4) - (7) the client image ranges (A_endA.v:123-124, A1_headA.v:88-89, :96-97) *)
  Definition aci_file_lawA_r2 : Prop := exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Definition aci_buf_lawA_r2 : Prop := exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Definition aci_rseg_lawA_r2 : Prop :=
    exists iv, In iv CI /\ fst iv <= AddrA.img_lo /\ addr! (AddrA.seg1_lo + 0x1000) <= snd iv.
  Definition aci_bufh_lawA_r2 : Prop :=
    exists iv, In iv CI /\ fst iv <= AddrA.d_ofl_lock /\ addr! (AddrA.d_stdin__buf + 0x20) <= snd iv.
  (** edition 2: (8) dsl.c's statics, (9) the errno cell (A1_headA.v:90-91) *)
  Definition aci_dslc_lawA_r2 : Prop :=
    exists iv, In iv CI /\ fst iv <= ArmStmtA.A_DSLC_LO /\ ArmStmtA.A_DSLC_HI <= snd iv.
  Definition aci_errno_lawA_r2 : Prop :=
    exists iv, In iv CI /\ fst iv <= RTlsA.RERRNO_A /\ RTlsA.RERRNO_A + 4 <= snd iv.
  (** edition 3: (10) - (11) the RELRO cells' laws (A1_headA.v:92-93), (12) the auxv cell, (13) the stack guard (:94-95) *)
  Definition aci_gotstd_lawA_r2 : Prop := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.got_std_lawA.
  Definition aci_stdc_lawA_r2 : Prop := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.stdc_lawA.
  Definition aci_auxv_lawA_r2 : Prop :=
    exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Definition aci_ssp_lawA_r2 : Prop :=
    exists iv, In iv CI /\ fst iv <= AddrA.d___stack_chk_guard /\ AddrA.d___stack_chk_guard + 8 <= snd iv.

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
    al_aci_gotstd : aci_gotstd_lawA_r2;
    al_aci_stdc : aci_stdc_lawA_r2;
    al_aci_auxv : aci_auxv_lawA_r2;
    al_aci_ssp : aci_ssp_lawA_r2 }.
End AsanLaws.
