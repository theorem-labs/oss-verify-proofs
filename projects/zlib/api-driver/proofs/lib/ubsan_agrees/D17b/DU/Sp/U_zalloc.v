(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                   + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]








 *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                 , map                *)
Import -(notations) DslBytes DslState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RMallocRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RMallocTree. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU Require Import RunDraw. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import F_memset.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpVm. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import U_libwrap.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition U_DSL_ZALLOC : Z := AddrU.f_dsl_zalloc.
Definition U_RAW_MALLOC : Z := AddrU.f_allocinj_alloc_raw_malloc.
Definition ZALLOC_STACK : Z := 32 + RMALLOC_STACK.

Section Zalloc.
  Context {rc : runConstT} {T H : Type}.
  Hypothesis MALLOC : rmalloc_stmt.
  Variable L : dsl_limits.
  Hypothesis LBUF : DSL_BUF_MAX L = 65536%N.
  Hypothesis LLIVE : DSL_LIVE_MAX L = 4194304%N.
  Hypothesis LHDR : DSL_ARENA_HDR L = 16%N.

  (** the D-state after a granted allocation of [t] bytes at model pointer [p] (DslPrimD.dsl_zalloc's update) *)
  Definition zgrant (d : dstate bptr T H) (p : bptr) (t : Z) : dstate bptr T H :=
    sd_arena_calls (sd_live (sd_arena d ((p, t) :: d_arena d)) (d_live d + t)) (N.succ (d_arena_calls d)).

  (** run a silent machine prefix inside an [implM] goal *)
  Lemma implM_prefix : forall {A} (c : Monad.M PState A) s Q ms,
    evt psegs (fun ms' => implM psegs c s Q ms') ms -> implM psegs c s Q ms.
  Proof. intros A c s Q ms H0. eapply implM_evt; [exact H0|]. intros ms' H'; exact H'. Qed.

  (** [d0 <- getD ;; f d0] at [d] is [f d d] *)
  Lemma implM_getD : forall {A} (f : dstate bptr T H -> MD PState bptr T H A) d s Q ms,
    implM psegs (f d d) s Q ms -> implM psegs (bindD getD f d) s Q ms.
  Proof.
    intros A f d s Q ms H0. unfold bindD, getD.
    eapply implM_bind with (Q1 := fun a s' ms' => a = (d, d) /\ s' = s /\ ms' = ms).
    - apply implM_ret. apply evt_done. auto.
    - intros a s' ms' (-> & -> & ->). cbn [fst snd]. exact H0.
  Qed.

  (** [modify f ;;; ret b] at [d] *)
  Lemma implM_modify_ret : forall {B} (f : dstate bptr T H -> dstate bptr T H) (b : B) d s
      (Q : B * dstate bptr T H -> PState -> machine_state -> Prop) ms,
    evt psegs (Q (b, f d) s) ms -> implM psegs (bindD (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.modify f) (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.ret b) d) s Q ms.
  Proof.
    intros B f b d s Q ms H0. unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.modify, OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.ret. eapply implMD_bind with (Q1 := fun p s' ms' => p = (tt, f d) /\ s' = s /\ ms' = ms).
    - apply implMD_modify. apply evt_done. auto.
    - intros a d' s' ms' (E & -> & ->). inversion E; subst. apply implMD_ret. exact H0.
  Qed.

  Lemma rheap_pres_refl' : forall LB SP m, rheap_pres LB SP m m.
  Proof. intros LB SP m a _ _. split; [reflexivity| intros W; exact W]. Qed.

  (** the fresh zeroed block as header cells + payload chunk *)
  Lemma zero_block_split : forall m A n, 0 <= n ->
    rw_cells psegs m A [CB (Z.to_nat (16 + n)) (repeat (Z_to_bv 8 (0 mod 256)) (Z.to_nat (16 + n)))] ->
    rw_cells psegs m A [CB 8 (repeat (Z_to_bv 8 0) 8); CB 8 (repeat (Z_to_bv 8 0) 8)]
    /\ rw_cells psegs m (A + 16) [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))].
  Proof.
    intros m A n N0 H0.
    assert (R : rw_cells psegs m A ([CB 8 (repeat (Z_to_bv 8 0) 8); CB 8 (repeat (Z_to_bv 8 0) 8)] ++ [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))])).
    { eapply rw_cells_recast; [exact H0| | |].
      - cbn. repeat split; try reflexivity. apply repeat_length.
      - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. change (0 mod 256) with 0.
        rewrite <- !repeat_app. f_equal. lia.
      - cbn [cells_size csize app]. lia. }
    apply (proj1 (rw_cells_app psegs m A _ _)) in R. destruct R as [R1 R2]. split; [exact R1|].
    cbn [cells_size csize Nat.add] in R2. replace (A + Z.of_nat 16) with (A + 16) in R2 by lia. exact R2.
  Qed.

  (** writes confined to the stack window [lo, SP) preserve every client address of the allocator interface *)
  Lemma rheap_pres_of_stack_munch : forall s0 LB SP lo0 W m m',
    RHEAP s0 LB m -> munch W m m' -> wmono psegs m m' ->
    Forall (fun iv : Z * Z => lo0 <= fst iv /\ snd iv <= SP) W -> ATOP <= lo0 -> AddrU.img_hi <= lo0 ->
    rheap_pres LB SP m m'.
  Proof.
    intros s0 LB SP lo0 W m m' HP MU WM FW CE GT a Ha HC. split; [| intros W0; apply WM; exact W0].
    apply MU. unfold wa. rewrite unsigned_lit by lia.
    assert (OUT : forall x, (x < lo0 \/ SP <= x) -> outside W x).
    { intros x Hx. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [lia| apply IH; exact F2]. }
    apply OUT. destruct HC as [HC|[HC|HC]]; [lia| lia|].
    destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (_ & _ & _ & R4 & _). lia.
  Qed.

  (** what the CALL preserves for the caller: every client address of the allocator interface (stack at/above sp,
      image data outside the allocator statics, the blocks of [LB]) except V's arena/live fields [vA+176, vA+192) *)
  Definition vwin_al (vA : Z) (a : Z) : Prop := vA + 176 <= a < vA + 192.
  Definition zalloc_pres (LB : list block) (sp vA : Z) (m m' : word -> option byte) : Prop := rpres LB sp (vwin_al vA) m m'.

  Lemma zalloc_pres_of_stack_munch : forall s0 LB sp vA lo0 W m m',
    RHEAP s0 LB m -> munch W m m' -> wmono psegs m m' ->
    Forall (fun iv : Z * Z => lo0 <= fst iv /\ snd iv <= sp) W -> ATOP <= lo0 -> AddrU.img_hi <= lo0 ->
    zalloc_pres LB sp vA m m'.
  Proof.
    intros s0 LB sp vA lo0 W m m' HP MU WM FW CE GT. unfold zalloc_pres, rpres. intros a Ha HC _.
    exact (rheap_pres_of_stack_munch s0 LB sp lo0 W m m' HP MU WM FW CE GT a Ha HC).
  Qed.

  (** the granted path: malloc ([rheap_pres]), then memset of the NEW block + the two V stores + the callee frame *)
  Lemma zalloc_pres_grant : forall s0 s1 LB sp vA lo0 A n p m m2 m',
    RHEAP s0 LB m -> rheap_pres LB sp m m2 ->
    munch [(A, A + n); (vA + 176, vA + 192); (sp - 32, sp)] m2 m' -> wmono psegs m2 m' ->
    RHEAP s1 ((p, A, n) :: LB) m' -> ATOP <= lo0 -> AddrU.img_hi <= lo0 -> lo0 <= sp - 32 ->
    zalloc_pres LB sp vA m m'.
  Proof.
    intros s0 s1 LB sp vA lo0 A n p m m2 m' HP PR MU WM HP' CE GT LO. unfold zalloc_pres, rpres, vwin_al. intros a Ha HC NV.
    destruct (PR a Ha HC) as [E1 W1].
    assert (OUT : outside [(A, A + n); (vA + 176, vA + 192); (sp - 32, sp)] a).
    { cbn. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP' (or_introl eq_refl)) as BR. cbn in BR.
      destruct BR as (B1 & B2 & B3 & B4 & B5).
      destruct HC as [HC|[HC|HC]].
      - repeat split; lia.
      - destruct HC as [HC _]. repeat split; lia.
      - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (_ & _ & _ & R4 & _).
        pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP') as ND. cbn in ND. apply List.NoDup_cons_iff in ND. destruct ND as [NI ND'].
        assert (NE : blk_id (p, A, n) <> blk_id b).
        { intros E. apply NI. apply in_map_iff. exists b. split; [symmetry; exact E| exact Hb]. }
        pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP' (or_introl eq_refl) (or_intror Hb) NE) as DJ.
        cbn in DJ. repeat split; lia. }
    split.
    - rewrite <- E1. apply MU. rewrite wa_unsigned by lia. exact OUT.
    - intros W0. apply WM. apply W1. exact W0.
  Qed.

  (** what the caller gets back; [r] = (granted?, d') of the model *)
  Definition dsl_zalloc_post (x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (F : bvmap 5 word) (fc : bv 32) (ra : word)
      (sp vA n : Z) (v : vmc) (d : dstate bptr T H) (s : PState) (LB : list block) (lo B : Z) (m : word -> option byte)
      (r : bool * dstate bptr T H) (s' : PState) (ms' : machine_state) : Prop :=
    exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : word -> option byte) (errv' : word),
      ms' = MS (mkR ra (Z_to_bv 64 sp) x3 (Z_to_bv 64 RATP) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom psegs)
      /\ mem_inv psegs m' /\ stk psegs m' lo sp /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' B /\ ps_so s' = ps_so s
      /\ zalloc_pres LB sp vA m m'
      /\ match r with
         | (true, d') => exists (p : bptr) (A : Z) (m2 : word -> option byte),
             d' = zgrant d p (16 + n) /\ a0 = Z_to_bv 64 (A + 16) /\ rblock_range A (16 + n) /\ mv_live v + (16 + n) <= 4194304
             /\ rheap_pres LB sp m m2 /\ munch [(A, A + (16 + n)); (vA + 176, vA + 192); (sp - 32, sp)] m2 m' /\ wmono psegs m2 m'
             /\ RHEAP s' ((p, A, 16 + n) :: LB) m'
             /\ rw_cells psegs m' A [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 (16 + n)); CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))]
             /\ VAT psegs m' vA (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.VmCells.set_arena v A (mv_live v + (16 + n)))
         | (false, d') => (65536 < n \/ 4194304 < mv_live v + (16 + n)) /\ d' = d /\ a0 = Z_to_bv 64 0
                          /\ munch [(sp - 32, sp)] m m' /\ wmono psegs m m' /\ RHEAP s' LB m' /\ VAT psegs m' vA v
         end.

  Lemma dsl_zalloc_spec : forall (sp vA n lo B : Z) (v : vmc) (d : dstate bptr T H) (s : PState) (LB : list block)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32) (errv : word)
      (x1 x3 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> vmc_wf v -> vA mod 8 = 0 -> sp <= vA -> vA + VSIZE <= B -> mv_live v = d_live d -> 0 <= mv_live v <= 4194304 ->
    0 <= n < 2^64 ->
    RHEAP s LB m -> rauxv_ok m B -> sp <= B -> B <= 2^47 -> stk psegs m lo sp -> ATOP <= lo -> AddrU.img_hi <= lo -> lo <= sp - ZALLOC_STACK -> sp mod 16 = 0 ->
    rw_cells psegs m RERRNO [C4 errv] -> mem_inv psegs m -> frm0 fc ->
    implM psegs (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc raw_malloc L (Z.to_N n) d) s
          (dsl_zalloc_post x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 F fc x1 sp vA n v d s LB lo B m)
          (MS (mkR x1 (Z_to_bv 64 sp) x3 (Z_to_bv 64 RATP) x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 n) x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (Z_to_bv 64 U_DSL_ZALLOC) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V WF AL SPV VB LIVE LR NR HP AUX SPB B47 ST CEIL GT LO SP16 ERR MI FRM.
    assert (VB2 : vA + 648 <= 2^64) by (unfold VSIZE in VB; lia).
    unfold ZALLOC_STACK, RMALLOC_STACK, VSIZE in *. unfold RERRNO in *.
    pose proof (wf_live v WF) as R1. pose proof (wf_arena v WF) as R2. unfold zu64 in R1, R2.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : sp <= 2^64) by (destruct ST as (? & ? & _); lia).
    pose proof (munch_refl [(sp - 32, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc. rewrite LBUF, LLIVE, LHDR. unfold U_DSL_ZALLOC.
    (* the monadic head: getD, then the cap tests *)
    apply implM_getD.
    vat_open V.
    destruct (N.ltb_spec 65536 (Z.to_N n)) as [NBIG|NOK].
    { (* n > 65536: NULL without calling malloc *)
      assert (NB : 65536 < n) by (apply N2Z.inj_lt in NBIG; rewrite Z2N.id in NBIG by lia; cbn in NBIG; lia).
      apply implMD_ret.
      (* prologue stores ; lui ; bltu taken ; li a0,0 ; epilogue ; ret *)
      zstep. carve_frame 32%nat ST. zstep. zstep. zstep. zstep. zstep. zstep. br_t Br. clear Br.
      zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep. zstep.
      apply evt_done. unfold dsl_zalloc_post. do 17 eexists.
      split; [reflexivity|]. split; [exact MI|]. split; [exact ST|]. split; [exact ERR|].
      split; [eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|]; constructor; [cbn; unfold RAUXV_CELL; lia| constructor]|].
      split; [reflexivity|].
      split; [eapply (zalloc_pres_of_stack_munch s LB sp vA lo); [exact HP| exact MU| exact WM| constructor; [cbn; lia| constructor]| exact CEIL| exact GT]|].
      split; [lia|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|].
      split; [eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|]; constructor; [left; cbn; lia| constructor]|].
      vat_close. exact V. }
    assert (NS : n <= 65536) by (apply N2Z.inj_le in NOK; rewrite Z2N.id in NOK by lia; cbn in NOK; lia).
    (* prologue ; lui ; bltu not taken ; mv s0 ; andi ; bnez (guard) ; ld live ; addi total ; add ; lui 4 MiB ; bgeu *)
    apply implM_prefix.
    zstep. carve_frame 32%nat ST. zstep. zstep. zstep. zstep. zstep. zstep. br_f Br. clear Br.
    zstep. zstep. zstep. rewrite (land7_mod8 vA) by lia. br_f G0. clear G0.
    zstep. zstep. zstep. zstep. zstep.
    destruct (N.ltb_spec 4194304 (Z.to_N (d_live d) + (16 + Z.to_N n))) as [LBIG|LOK].
    { (* live cap exceeded: NULL *)
      assert (LB2 : 4194304 < mv_live v + (16 + n)) by (apply N2Z.inj_lt in LBIG; rewrite N2Z.inj_add, N2Z.inj_add, !Z2N.id in LBIG by lia; cbn in LBIG; lia).
      br_f Br. clear Br. apply evt_done. apply implMD_ret.
      zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep. zstep.
      apply evt_done. unfold dsl_zalloc_post. do 17 eexists.
      split; [reflexivity|]. split; [exact MI|]. split; [exact ST|]. split; [exact ERR|].
      split; [eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|]; constructor; [cbn; unfold RAUXV_CELL; lia| constructor]|].
      split; [reflexivity|].
      split; [eapply (zalloc_pres_of_stack_munch s LB sp vA lo); [exact HP| exact MU| exact WM| constructor; [cbn; lia| constructor]| exact CEIL| exact GT]|].
      split; [lia|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|].
      split; [eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|]; constructor; [left; cbn; lia| constructor]|].
      vat_close. exact V. }
    assert (LOK2 : mv_live v + (16 + n) <= 4194304) by (apply N2Z.inj_le in LOK; rewrite N2Z.inj_add, N2Z.inj_add, !Z2N.id in LOK by lia; cbn in LOK; lia).
    br_t Br. clear Br.
    (* mv a0,s1 ; jal                      ; [there] j malloc *)
    zstep. zstep. zstep. apply evt_done.
    replace (Z.of_N (16 + Z.to_N n)) with (16 + n) by lia.
    eapply implMD_bind with (Q1 := fun p s' ms' =>
        rmalloc_post (Z_to_bv 64 (addr! (AddrU.f_dsl_zalloc + 0x60))) (Z_to_bv 64 (sp + -32)) x3 (Z_to_bv 64 RATP) (Z_to_bv 64 vA) (Z_to_bv 64 (n + 16))
                     x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 F fc s LB (16 + n) lo B _ (fst p) s' ms' /\ snd p = d).
    { eapply implMD_liftP.
      - unfold rmalloc_stmt in MALLOC.
        eapply (MALLOC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s LB (16 + n) lo B errv);
          rewrite ?(unsigned_lit (sp + -32)) by lia.
        + eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|]. constructor; [left; cbn; lia| constructor].
        + eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|]. constructor; [cbn; unfold RAUXV_CELL; lia| constructor].
        + lia.
        + exact ST.
        + exact CEIL.
        + unfold RMALLOC_STACK. lia.
        + rewrite (unsigned_lit RATP) by (unfold RATP; lia). unfold RATP. replace ((addr! (AddrU.d_builtin_tls + 0xc8)) + -164) with (addr! (AddrU.d_builtin_tls + 0x24)) by reflexivity. exact ERR.
        + exact MI.
        + reflexivity.
        + f_equal. lia.
        + lia.
      - intros a s' ms' PO. apply evt_done. split; [exact PO| reflexivity]. }
    cbv beta. intros r d' s' ms' [PO E]. cbn [fst snd] in PO, E. subst d'.
    destruct r as [p|]; [| apply implMD_unr].
    destruct PO as (t0 & t1 & t2 & ra0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3 & t4 & t5 & t6 & m2 & errv2 & -> & MI2 & ST2 & ERR2 & AUX2 & HPR & FAE & SOE & RR).
    destruct RR as (A & junkb & -> & BR & HEAP2 & BLK & _).
    pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
    rewrite ?(unsigned_lit (sp + -32)) in ST2, HPR by lia. rewrite (unsigned_lit RATP) in ERR2 by (unfold RATP; lia). unfold RATP in ERR2.
    replace ((addr! (AddrU.d_builtin_tls + 0xc8)) + -164) with (addr! (AddrU.d_builtin_tls + 0x24)) in ERR2 by reflexivity.
    replace (ret_pc (Z_to_bv 64 (addr! (AddrU.f_dsl_zalloc + 0x60)))) with (Z_to_bv 64 (addr! (AddrU.f_dsl_zalloc + 0x60))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
    assert (FR2 : rw_cells psegs m2 (sp + -32) [C8 x18; C8 x9; C8 x8; C8 x1]) by (eapply rheap_pres_rw_cells; [exact HPR| exact FR| left; lia]).
    assert (V2 : rw_cells psegs m2 vA (vcells v)) by (eapply rheap_pres_rw_cells; [exact HPR| vat_close; exact V| left; lia]).
    clear FR V ST MI ERR.
    pose proof (munch_refl [(A, A + (16 + n)); (vA + 176, vA + 192); (sp - 32, sp)] m2) as MU2. pose proof (wmono_refl psegs m2) as WM2.
    apply implM_modify_ret.
    (* beqz a0 (not taken: A > 0) ; mv s2,a0 ; li a1,0 ; mv a2,s1 ; jal memset *)
    zstep. br_f Br. clear Br. zstep. zstep. zstep. zstep.
    vat_open V2.
    replace (n + 16) with (16 + n) by lia.
    call (memset_specZ A 0 (16 + n)); [lia| lia| lia| lia| exact BLK| exact MI2|].
    apply zero_block_split in POST; [| lia]. destruct POST as [BH BP].
    (* andi a0,s2,15 ; bnez -> trap ; ld arena ; sd size ; sd next ; ld live ; add ; li -16 ; sd arena ; sd live ; bgeu -> trap ; addi a0 ; j *)
    zstep. zstep. rewrite (land15_mod16 A) by lia. br_f G1. clear G1.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. br_f G2. clear G2. zstep. zstep.
    (* epilogue *)
    zstep. zstep. zstep. zstep. zstep. release_frame FR2 ST2 sp. zstep.
    (* the post *)
    apply evt_done. unfold dsl_zalloc_post. do 17 eexists.
    split; [reflexivity|]. split; [exact MI|]. split; [exact ST2|]. split; [exact ERR2|].
    split; [eapply rauxv_ok_frame; [exact AUX2| exact MU2| exact WM2|];
            constructor; [cbn; unfold RAUXV_CELL; lia| constructor; [cbn; unfold RAUXV_CELL; lia| constructor; [cbn; unfold RAUXV_CELL; lia| constructor]]]|].
    split; [exact SOE|].
    split; [eapply (zalloc_pres_grant s s' LB sp vA lo A (16 + n) p m m2); [exact HP| | exact MU2| exact WM2| | exact CEIL| exact GT| lia]; [| eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HEAP2| exact MU2| exact WM2|]; constructor; [right; right; exists (p, A, 16 + n); split; [left; reflexivity| cbn; lia]|]; constructor; [left; cbn; lia|]; constructor; [left; cbn; lia| constructor]];
            eapply rheap_pres_trans; [| eapply rheap_pres_weaken; [exact HPR| lia| intros b Hb; exact Hb]];
            eapply (rheap_pres_of_stack_munch s LB sp lo); [exact HP| exact MU| exact WM| constructor; [cbn; lia| constructor]| exact CEIL| exact GT]|].
    exists p, A, m2. split; [reflexivity|]. split; [reflexivity|]. split; [exact BR|]. split; [exact LOK2|].
    split. { eapply rheap_pres_trans; [| eapply rheap_pres_weaken; [exact HPR| lia| intros b Hb; exact Hb]].
             eapply (rheap_pres_of_stack_munch s LB sp lo); [exact HP| exact MU| exact WM| | exact CEIL| exact GT].
             constructor; [cbn; lia| constructor]. }
    split; [exact MU2|]. split; [exact WM2|].
    split.
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HEAP2| exact MU2| exact WM2|].
      constructor; [right; right; exists (p, A, 16 + n); split; [left; reflexivity| cbn; lia]|].
      constructor; [left; cbn; lia|]. constructor; [left; cbn; lia| constructor]. }
    split.
    { apply (proj2 (rw_cells_app psegs m3 A [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 (16 + n))] [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))])).
      split; [exact BH|]. cbn [cells_size csize Nat.add]. replace (A + Z.of_nat 16) with (A + 16) by lia. exact BP. }
    vat_close. exact V2.
  Qed.
End Zalloc.
