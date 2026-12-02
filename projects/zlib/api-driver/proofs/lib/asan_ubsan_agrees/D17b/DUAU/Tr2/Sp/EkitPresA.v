(*                      (                      ; api r2          ASAN+UBSAN, pin                     , lps         ):
   PROVISIONAL (    ): built over       (l0bn: ADslRanges, GlobShzA, the AU ExitA          placed) plus an     copy of
               's AU                    (published       , not provisional; not yet placed). Statements approved by
                      (   ).
   D17b/DUAU/Tr2/Sp/EkitPresA.v, the AU port of the 11-15 text
   D17b/Both/DUA/Sp/EkitPresA.v (      unreplayed copy, md5                                 ) by            (                ,
   TOOLS         ,            ): module paths only.
   RETARGET (         , by meaning, as             's ASan twin's three edits; one note per changed term):
   - RETARGET ekit_addrA (1): [11-15 literal pair] -> [addr! (AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x18),
     addr! (.. + 0x1c)): asan_flags_dont_use_directly + 0x18, UPRE_A's first cell;
   - RETARGET ekit_addrA (2): [11-15 literal pair] -> [AddrAU.d__ZN6__asanL14mu_for_globalsE, addr! (.. + 8)): mu_for_globals,
     UPRE_A's second cell;
   - RETARGET ekit_addrA (3): [11-15 literal pair] -> [AddrAU.l___start_asan_globals, AddrAU.l___stop_asan_globals): the
     descriptor table by meaning (171 descriptors of 64 bytes on the AU pin; 11-15: 172, the same section);
   - RETARGET odr_cellA: premise [11-15 literal pair] -> AddrAU.d___odr_asan_gen_fa_n <= a < AddrAU.d___odr_asan_gen_fa_n + 4,
     the four ODR indicator bytes (fa_n, _dist_code, _length_code, z_errmsg: consecutive, as 11-15; the relabel's end
     landed on the next symbol's name, d_tramp_ext, not used); its EA case split names the four bytes;
   - the comments name those bytes by symbol. Every other statement unchanged. *)
(* b6 DRAFT, UNBUILT: both twin of                    (template md5         ); made by                         *)
(* reloc14 e97a9998f153cfbb7fbbb71cc30083fe *)
(* S17 (         ,           , the D2 rebase): every image constant in this file is set 17's, moved from set 16 by
                     over the measured s16 -> s17 bands (.rodata +0, code +0x30 / +0x44 / +0x1d4 around dsl_step's
   D2 change and dslp_params_d2, .init/.fini_array +0x1d0, the rest of RELRO and all data +0x1c0, shadows with them;
   checked: ASAN_GLOBALS_A and UDESCS_A equal the s17 ELF's tables, artcells' static cells the s17 ELF's .data).
   'set-16' / 's16' in the comments below name the build they were first written for. *)
(*           (ASan layer, r0           ,        ekit       ): the exit kit is kept between arms. The ASan glue
   (          's SpineGlueA, as U's SpineGlueU with ekit / ekit_pres) carries ArmStmtA's [exit_kitA] across every arm
   and fragment with ONE Section hypothesis,
     ekit_presA : presFA F W m m' -> artcells m' -> glob_shzA m' -> exit_kitA m -> exit_kitA m',
   and [ekit_presA_inst] proves it at the instance: exit_kitA := ExitA.exit_kitA UnregA.UPRE_A, glob_shzA :=
   GlobShzA.glob_shz_tabA (r2), aci AI = ADslRanges.drv_img_ranges (artcells is not needed):
   - exit's own cells (ExitA.exit_cell_addrA) and UPRE_A's runtime cells (asan flags + 0x18, mu_for_globals, the AU
     pin's 171 descriptors) lie in aci outside ArmStmtA.alib_w, which presFA keeps for every F and W ([ekit_addr_aciA]);
   - UPRE_A's four ODR indicator bytes (AddrAU.d___odr_asan_gen_fa_n .. + 3) lie inside alib_w, but in the loaded rw-
     segment, so mrd and wview fall back to the segment where the memory has no byte: they hold at every memory
     ([odr_cellA]);
   - UPRE_A's three shadow windows are GlobShzA r2's glob_windowsA.
   Statements and proofs only. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ADslRanges.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ExitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require UnregA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StdioFilesA.
Import ListNotations.
Open Scope Z_scope.

Notation mem := (word -> option byte).

Section EkitPresA.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

(** presFA keeps every aci address outside alib_w, for any F and W *)
Lemma presFA_magreeA : forall AI F W (m m' : mem) (P : Z -> Prop),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.presFA AI F W m m' ->
  (forall a, P a -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) a /\ ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.alib_w a) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.DrvAgree.magree OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs P m m'.
Proof.
  intros AI F W m m' P H HP a Ha Pa. apply H; [exact Ha|].
  unfold ArmStmtA.aclientA. right; right; right; left. exact (HP a Pa).
Qed.

Lemma in_ranges_consA : forall iv l a, fst iv <= a < snd iv \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges l a -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges (iv :: l) a.
Proof.
  intros iv l a [H|(iv' & I & H)].
  - exists iv. split; [left; reflexivity| exact H].
  - exists iv'. split; [right; exact I| exact H].
Qed.

(** the kit's cells presFA keeps: exit's, and UPRE_A's runtime cells *)
Definition ekit_addrA (a : Z) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ExitA.exit_cell_addrA a
  \/ (addr! (AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x18) <= a < addr! (AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x1c))
  \/ (AddrAU.d__ZN6__asanL14mu_for_globalsE <= a < addr! (AddrAU.d__ZN6__asanL14mu_for_globalsE + 8))
  \/ (AddrAU.l___start_asan_globals <= a < AddrAU.l___stop_asan_globals).

Lemma ekit_addr_aciA : forall a, ekit_addrA a ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ADslRanges.drv_img_ranges a /\ ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.alib_w a.
Proof.
  intros a Ha. unfold ekit_addrA, ExitA.exit_cell_addrA, StdioFilesA.ssp_guard in Ha.
  repeat match type of Ha with _ \/ _ => destruct Ha as [Ha|Ha] end.
  all: split;
    [ unfold ADslRanges.drv_img_ranges;
      solve [repeat (apply in_ranges_consA; cbn [fst snd]; first [left; lia| right])]
    | unfold ArmStmtA.alib_w, ArmStmtA.A_DSLC_LO, ArmStmtA.A_DSLC_HI, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RERRNO_A; lia ].
Qed.

(** the four ODR indicator bytes: readable and writable at any memory (the rw- segment backs them) *)
Lemma odr_cellA : forall (m : mem) a, AddrAU.d___odr_asan_gen_fa_n <= a < AddrAU.d___odr_asan_gen_fa_n + 4 -> exists o, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m a [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 o].
Proof.
  intros m a Ha.
  assert (RW : exists o, mrd psegs m (wa a) = Some o /\ wview psegs m (wa a) <> None).
  { assert (EA : a = AddrAU.d___odr_asan_gen_fa_n \/ a = AddrAU.d___odr_asan_gen__dist_code
                 \/ a = AddrAU.d___odr_asan_gen__length_code \/ a = AddrAU.d___odr_asan_gen_z_errmsg) by lia.
    destruct (m (wa a)) as [b|] eqn:Em.
    - exists b. unfold mrd, wview. rewrite Em. split; [reflexivity| discriminate].
    - destruct (seg_rom psegs (wa a)) as [b|] eqn:Es.
      + exists b. unfold mrd. rewrite Em, Es. split; [reflexivity|].
        unfold wview. rewrite Em. destruct EA as [ -> | [ -> | [ -> | -> ]]]; vm_compute; discriminate.
      + exfalso. destruct EA as [ -> | [ -> | [ -> | -> ]]]; vm_compute in Es; discriminate. }
  destruct RW as (o & R & W). exists o. split.
  - split; [cbn; tauto|]. split; [lia|]. split; [cbn; lia|].
    intros i Hi. cbn in Hi. destruct i as [|i]; [|lia]. cbn. rewrite Z.add_0_r. exact R.
  - split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi.
    assert (i = 0) by lia. subst i. rewrite Z.add_0_r. exact W.
Qed.

(** THE KEEP LAW at the instance (          's ekit_presA without its artcells antecedent) *)
Lemma ekit_presA_inst : forall AI F W (m m' : mem),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ADslRanges.drv_img_ranges ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.presFA AI F W m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.GlobShzA.glob_shz_tabA m' ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ExitA.exit_kitA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.UnregA.UPRE_A m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ExitA.exit_kitA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.UnregA.UPRE_A m'.
Proof.
  intros AI F W m m' ACI P G [C U].
  assert (AG : DrvAgree.magree psegs ekit_addrA m m').
  { apply (presFA_magreeA AI F W m m' ekit_addrA P). intros a Ha. rewrite ACI. exact (ekit_addr_aciA a Ha). }
  split.
  - apply (ExitA.exit_cellsA_frame m m' C). eapply ExitA.magree_weakenA; [exact AG| intros a Ha; left; exact Ha].
  - destruct U as (H2 & H7 & D & _ & _ & _ & _ & _ & _ & _).
    destruct (GlobShzA.glob_windowsA m' G) as (W1 & W2 & W3).
    unfold UnregA.UPRE_A.
    split; [eapply (DrvAgree.rw_cells_magree psegs _ _ _ _ _ AG H2); intros a Ha;
            cbn [cells_size csize Nat.add] in Ha; unfold ekit_addrA; lia|].
    split; [eapply (DrvAgree.rw_cells_magree psegs _ _ _ _ _ AG H7); intros a Ha;
            cbn [cells_size csize Nat.add] in Ha; unfold ekit_addrA; lia|].
    split; [eapply UnregA.udescsA_magree; [exact D| exact AG|]; rewrite UnregA.UDESCS_A_len;
            intros a Ha; unfold ekit_addrA; lia|].
    split; [apply odr_cellA; lia|]. split; [apply odr_cellA; lia|].
    split; [apply odr_cellA; lia|]. split; [apply odr_cellA; lia|].
    split; [exact W1|]. split; [exact W2| exact W3].
Qed.

End EkitPresA.
