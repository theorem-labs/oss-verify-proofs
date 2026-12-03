(*                        (claim             ,                  ;            's assignment          , I1 of the AU instance
   layer in the A shape,                           section       ; its correction          ): EDITION 1 of
                              , THE AU twin of          's placed                            (        ) l.40-49, AI_I and
   aci_I_eq ONLY, word for word with DUA -> DUAU: the ASan arm machine's allocator interface at THE instance (named by
   the hand-off                      ) and its client ranges. NOT here (                     ): img_factsI / lawsI (AU
   ASpMachI4 takes REPL / LAWS instead) and KEEPC_I (its imports would drag the zlib-walk and spine-kit twins into the
   closure of AU AsanLawsAI, which uses this text; a KEEPC at the instance goes in a separate later text).
   Over          's AU AsanW/AInstanceF (        , published          ): AI_of / AHI_free in its Section CANSEC2; aci_I is
                   's (placed): drv_img_ranges, so aci_I_eq holds by conversion. *)
(* EDITION 2 (                      ;                                 's                    shows AU AsanLawsAI uses
   img_factsI): ADDITIVE, every ed.1 sentence byte for byte. + Theorem img_factsI : ASpMachOf.img_factsA AI_I
   GlobShzTopA.glob_shzTopA, the DUA ASpMachI (7b537cd1) l.51-72 form with DUA -> DUAU: GS_FRAME by GlobShzTopA.gs_frameTopA;
   the five client cells (stdout FILE, its buffer, dsl.c's statics [A_DSLC_LO, A_DSLC_HI), errno, auxv) each in one row of
   the AU ADslRanges.drv_img_ranges BY AddrAU NAME, checked against the AU values by aci_row's vm_compute (the AU table has
   an extra UBSan row: no DUA bound is reused); the RELRO cells by RelroCellsA's placed _ok lemmas; GS_SPINE by
   GlobShzTopA.gs_spineTopA. Still no KEEPC_I (                     ). *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface AInstanceF ADslRanges.
(* ED.2: img_factsI's inputs (placed) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require GlobShzTopA RelroCellsA ASpMachOf.
Import ListNotations.
Open Scope Z_scope.

Section ASpMachI.
  Context {rc : runConstT}.

  Definition AI_I : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AInstanceF.AI_of
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AInstanceF.AHI_free.

  Lemma aci_I_eq : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI_I
                   = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ADslRanges.drv_img_ranges.
  Proof using rc. reflexivity. Qed.

  (* ED.2: one AU drv_img_ranges row covers [P, P + n); constr arguments (AddrAU names are notations) *)
  Local Tactic Notation "aci_row" constr(lo) constr(hi) :=
    exists (lo, hi); split;
      [ apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AInstanceF.AI_of_DRV_CI;
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ADslRanges.drv_img_ranges; cbn [List.In];
        repeat (first [left; reflexivity | right])
      | cbn [fst snd]; split; apply Z.leb_le; vm_compute; reflexivity ].

  (** ED.2: the image facts at THE instance (DUA l.59-72) *)
  Theorem img_factsI : ASpMachOf.img_factsA AI_I GlobShzTopA.glob_shzTopA.
  Proof using rc.
    constructor.
    - exact (GlobShzTopA.gs_frameTopA AI_I aci_I_eq).
    - aci_row (AddrAU.d___stderr_FILE) (addr! (AddrAU.d___stdin_used + 8)).     (* __stdout_FILE, 232 bytes *)
    - aci_row (AddrAU.d_ofl_lock) (addr! (AddrAU.d_stdin__buf + 0x38)).         (* its buffer, 1024 bytes *)
    - aci_row (addr! (AddrAU.d__ZN7__ubsan11ubsan_flagsE + 8)) (addr! (AddrAU.d__ZZ8logDWARFE3log + 2)).
                                                                                   (* dsl.c's statics [A_DSLC_LO, A_DSLC_HI) *)
    - aci_row (addr! (AddrAU.d_builtin_tls + 0x20)) (addr! (AddrAU.d_builtin_tls + 0x28)).   (* errno, 4 bytes *)
    - exact RelroCellsA.got_std_lawA_ok.
    - exact RelroCellsA.stdc_lawA_ok.
    - aci_row (AddrAU.d___libc) (addr! (AddrAU.d___libc + 0x10)).               (* __libc.auxv, 8 bytes *)
    - exact GlobShzTopA.gs_spineTopA.
  Qed.
End ASpMachI.
