(*                         (claim                ; RULING     names kept): r2 port of the 11-15         D17b/DUA/Sp/EkitPresA.v
   (replay-free) to D17b/DUA/Tr2/Sp/EkitPresA.v =           's relabel e12x base (          relabel_a1 + repath_a1) with three
   edits by meaning, not by value: ekit_addrA's descriptor table is r2's asan_globals section [AddrA.l___start_asan_globals,
   AddrA.l___stop_asan_globals) (171 descriptors of 64 bytes, UnregA r2's UDESCS_A,             ); odr_cellA's range ends at
   AddrA.d___odr_asan_gen_fa_n + 4 (the four ODR indicator bytes fa_n, _dist_code, _length_code, z_errmsg; the base had the
   next symbol's name); the comment below names those bytes. Imports ExitA (         ) and UnregA (            ). *)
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
   - exit's own cells (ExitA.exit_cell_addrA) and UPRE_A's runtime cells (asan flags + 0x18, mu_for_globals, the r2
     descriptors: 171) lie in aci outside ArmStmtA.alib_w, which presFA keeps for every F and W ([ekit_addr_aciA]);
   - UPRE_A's four ODR indicator bytes (AddrA.d___odr_asan_gen_fa_n .. + 3) lie inside alib_w, but in the loaded rw-
     segment, so mrd and wview fall back to the segment where the memory has no byte: they hold at every memory
     ([odr_cellA]);
   - UPRE_A's three shadow windows are GlobShzA r2's glob_windowsA.
   Statements and proofs only. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface ADslRanges.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ExitA UnregA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StdioFilesA.
Import ListNotations.
Open Scope Z_scope.

Notation mem := (word -> option byte).

Section EkitPresA.
Context {rc : runConstT}.

(** presFA keeps every aci address outside alib_w, for any F and W *)
Lemma presFA_magreeA : forall AI F W (m m' : mem) (P : Z -> Prop),
  ArmStmtA.presFA AI F W m m' ->
  (forall a, P a -> ABase.in_ranges (AMalloc_iface.aci AI) a /\ ~ ArmStmtA.alib_w a) ->
  DrvAgree.magree psegs P m m'.
Proof.
  intros AI F W m m' P H HP a Ha Pa. apply H; [exact Ha|].
  unfold ArmStmtA.aclientA. right; right; right; left. exact (HP a Pa).
Qed.

Lemma in_ranges_consA : forall iv l a, fst iv <= a < snd iv \/ ABase.in_ranges l a -> ABase.in_ranges (iv :: l) a.
Proof.
  intros iv l a [H|(iv' & I & H)].
  - exists iv. split; [left; reflexivity| exact H].
  - exists iv'. split; [right; exact I| exact H].
Qed.

(** the kit's cells presFA keeps: exit's, and UPRE_A's runtime cells *)
Definition ekit_addrA (a : Z) : Prop :=
  ExitA.exit_cell_addrA a \/ ((AddrA.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x18) <= a < (AddrA.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x1c)) \/ (AddrA.d__ZN6__asanL14mu_for_globalsE <= a < (AddrA.d__ZN6__asanL14mu_for_globalsE + 0x8)) \/ (AddrA.l___start_asan_globals <= a < AddrA.l___stop_asan_globals).

Lemma ekit_addr_aciA : forall a, ekit_addrA a ->
  ABase.in_ranges ADslRanges.drv_img_ranges a /\ ~ ArmStmtA.alib_w a.
Proof.
  intros a Ha. unfold ekit_addrA, ExitA.exit_cell_addrA, StdioFilesA.ssp_guard in Ha.
  repeat match type of Ha with _ \/ _ => destruct Ha as [Ha|Ha] end.
  all: split;
    [ unfold ADslRanges.drv_img_ranges;
      solve [repeat (apply in_ranges_consA; cbn [fst snd]; first [left; lia| right])]
    | unfold ArmStmtA.alib_w, ArmStmtA.A_DSLC_LO, ArmStmtA.A_DSLC_HI, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.RTlsA.RERRNO_A; lia ].
Qed.

(** the four ODR indicator bytes: readable and writable at any memory (the rw- segment backs them) *)
Lemma odr_cellA : forall (m : mem) a, AddrA.d___odr_asan_gen_fa_n <= a < AddrA.d___odr_asan_gen_fa_n + 4 -> exists o, rw_cells psegs m a [C1 o].
Proof.
  intros m a Ha.
  assert (RW : exists o, mrd psegs m (wa a) = Some o /\ wview psegs m (wa a) <> None).
  { assert (EA : a = AddrA.d___odr_asan_gen_fa_n \/ a = AddrA.d___odr_asan_gen__dist_code \/ a = AddrA.d___odr_asan_gen__length_code \/ a = AddrA.d___odr_asan_gen_z_errmsg) by lia.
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
  AMalloc_iface.aci AI = ADslRanges.drv_img_ranges ->
  ArmStmtA.presFA AI F W m m' -> GlobShzA.glob_shz_tabA m' ->
  ExitA.exit_kitA UnregA.UPRE_A m -> ExitA.exit_kitA UnregA.UPRE_A m'.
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
