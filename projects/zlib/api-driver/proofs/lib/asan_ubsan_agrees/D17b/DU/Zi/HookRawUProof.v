(** * DU/Zi/HookRawUProof: the proofs of HookRawU's three raw hook steps (pc-inflate).
    [zalloc_hook_denied_ok], [zalloc_hook_granted_ok] (from malloc's contract) and [zfree_hook_raw_ok] (from free's
    contract): Section hypotheses as in HookUProof / the kit's RF_main_*, discharged at assembly by RF_malloc_spec /
    RF_free_spec;               's contract is the proved                                 
    Section P walks dsl.c's hooks with MALLOC' / FREE' = rmalloc_stmt / rfree_stmt at AddrU.f_malloc / AddrU.f_free (the
    walks are HookUProof's, minus the D-state: the model is the raw step); Section Discharge instantiates them.
    Table form: addresses are AddrU names and [addr! (..)] for inner pcs; no build literal in the text. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import HookU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require Import HookRawU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.   (* rw_cells_app *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require F_allocinj_sched.   (*                    , qualified *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(*                          speed (proof only): the size of the 4096-byte         cell, stated once by vm_compute; the three
   EXT side goals rewrite with it before cbn (cbn over the unary nat 4096 cost 2-11 s user per sentence). *)
Lemma segUA11_cs_CB4096 : forall bs, Z.of_nat (cells_size [CB 4096 bs]) = 4096%Z.
Proof. intros bs. vm_compute. reflexivity. Qed.

Section P.
  Context {rc : runConstT}.
  (** U_zalloc's helpers (DU/Sp/U_zalloc.v, not built here), at T = zt, H = zobj *)
  Lemma implM_prefix' : forall {A} (c : Monad.M PState A) s Q ms,
    evt psegs (fun ms' => implM psegs c s Q ms') ms -> implM psegs c s Q ms.
  Proof. intros A c s Q ms H0. eapply implM_evt; [exact H0|]. intros ms' H'; exact H'. Qed.

  (** a 4-byte cell from four readable bytes of a writable window *)
  Lemma rw_cells_C4_of_bytes : forall (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc.MallocTree.mem) (a : Z) (b0 b1 b2 b3 : byte),
    0 <= a -> a + 4 <= 2^64 ->
    mrd psegs m (wa a) = Some b0 -> mrd psegs m (wa (a + 1)) = Some b1 ->
    mrd psegs m (wa (a + 2)) = Some b2 -> mrd psegs m (wa (a + 3)) = Some b3 ->
    wr_at psegs m a 4 ->
    rw_cells psegs m a [C4 (le_bytes_to_word [b0; b1; b2; b3])].
  Proof.
    intros m a b0 b1 b2 b3 A0 A4 R0 R1 R2 R3 W. split; [| exact W].
    split; [cbn; tauto|]. cbn [cells_bytes cbytes]. rewrite app_nil_r.
    rewrite F_fmt_fp_lib.le4_of_bytes by reflexivity.
    split; [exact A0|]. split; [cbn [length]; lia|].
    intros i Hi. cbn [length] in Hi.
    destruct i as [|[|[|[|i]]]]; cbn [nth_error Z.of_nat];
      [rewrite Z.add_0_r; exact R0| | | | lia].
    - replace (a + Z.pos 1) with (a + 1) by lia. exact R1.
    - replace (a + Z.pos 2) with (a + 2) by lia. exact R2.
    - replace (a + Z.pos 3) with (a + 3) by lia. exact R3.
  Qed.

  Lemma mrd_some_of_rom : forall (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc.MallocTree.mem) x, seg_rom psegs x <> None -> exists b, mrd psegs m x = Some b.
  Proof.
    intros m x H. unfold mrd. destruct (m x) as [b|]; [eauto|].
    destruct (seg_rom psegs x) as [b|]; [eauto| congruence].
  Qed.

  Lemma wview_some_of_seg : forall (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc.MallocTree.mem) x,
    match find_segment psegs (bv_unsigned x) 1 with
    | Some seg => if seg_writable seg then segment_byte_at (seg_bytes seg) (Z.to_N (bv_unsigned x - Z.of_N (seg_base seg)))
                  else None
    | None => None
    end <> None -> wview psegs m x <> None.
  Proof. intros m x H. unfold wview. destruct (m x); [discriminate| exact H]. Qed.

  (** dsl.c's fa_n always has a 4-byte cell: it lies in the writable data segment, so every byte reads (overlay or
      image) and is writable, whatever the memory. No caller has to track it. *)
  Lemma fa_n_cell : forall m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc.MallocTree.mem, exists v, rw_cells psegs m AddrU.d_fa_n [C4 v].
  Proof.
    intros m.
    destruct (mrd_some_of_rom m (wa AddrU.d_fa_n)) as [b0 B0]; [vm_compute; discriminate|].
    destruct (mrd_some_of_rom m (wa (AddrU.d_fa_n + 1))) as [b1 B1]; [vm_compute; discriminate|].
    destruct (mrd_some_of_rom m (wa (AddrU.d_fa_n + 2))) as [b2 B2]; [vm_compute; discriminate|].
    destruct (mrd_some_of_rom m (wa (AddrU.d_fa_n + 3))) as [b3 B3]; [vm_compute; discriminate|].
    eexists. apply rw_cells_C4_of_bytes; try lia; try eassumption.
    split; [lia|]. split; [lia|]. intros i Hi.
    assert (HC : i = 0 \/ i = 1 \/ i = 2 \/ i = 3) by lia.
    destruct HC as [E|[E|[E|E]]]; subst i; apply wview_some_of_seg; vm_compute; discriminate.
  Qed.

  (** the                contract at the table's entry, as a lemma:                                 (post = deny_post) *)
  Definition deny_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (bits n : Z) (ext : list Z) (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc.MallocTree.mem) : machine_state -> Prop :=
    fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (Z.b2z (DslState.aef_bit bits ext n))) a1 a2 a3 a4 a5 a6 a7
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom psegs)
      /\ munch [(PAEF_BLOCK + 8, PAEF_BLOCK + 12)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ rw_cells psegs m' (PAEF_BLOCK + 4) [C4 (Z_to_bv 64 bits); C4 (Z_to_bv 64 (DslBytes.m32 (n + 1)))].
  Lemma DENY : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc.MallocTree.mem) (bits n : Z) (ext : list Z) (rest : list byte),
    rw_cells psegs m PAEF_BLOCK [C1 (Z_to_bv 8 1)] ->
    rw_cells psegs m (PAEF_BLOCK + 4) [C4 (Z_to_bv 64 bits); C4 (Z_to_bv 64 n)] ->
    rw_cells psegs m (PAEF_BLOCK + 16) [C8 (Z_to_bv 64 (zlength ext))] ->
    rw_cells psegs m PAEF_EXT [CB 4096 (map (Z_to_bv 8) ext ++ rest)] ->
    (0 <= bits < 2^32)%Z -> (0 <= n < 2^32)%Z -> Forall (fun e => 0 <= e < 256)%Z ext ->
    mem_inv psegs m ->
    evt psegs (deny_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc bits n ext m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrU.f_aef_alloc_deny) fc None m (seg_rom psegs)).
  Proof. intros. apply F_allocinj_sched.aef_alloc_deny_spec with (rest := rest); assumption. Qed.

  Lemma Forall_firstn' {A} (P : A -> Prop) : forall n l, Forall P l -> Forall P (firstn n l).
  Proof. induction n as [|n IH]; intros [|x l] H; cbn; try constructor; inversion H; subst; [assumption| apply IH; assumption]. Qed.

  Lemma sched_ext_ok : forall cfg, Forall (fun b => 0 <= b < 256) cfg -> Forall (fun b => 0 <= b < 256) (sched_ext cfg).
  Proof.
    intros cfg H. destruct cfg as [|a [|b e]]; cbn [sched_ext]; try constructor.
    inversion H as [|? ? _ H1]; subst. inversion H1 as [|? ? _ H2]; subst.
    rewrite ltakeN_firstn. apply Forall_firstn'. exact H2.
  Qed.

  (** malloc's contract, as DU/RMalloc_iface.rmalloc_stmt states it, at the table's entry: rmalloc_stmt itself once
      RMALLOC_SYM := AddrU.f_malloc (            's DUImg / RMalloc_iface conversion) *)
  Hypothesis MALLOC' : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc.MallocTree.mem) (s : PState) (LB : list block) (n lo B : Z) (errv : word),
    RHEAP s LB m -> rauxv_ok m B -> bv_unsigned sp <= B ->
    stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - RMALLOC_STACK ->
    rw_cells psegs m (errno_addr tp) [C4 errv] -> mem_inv psegs m -> tp = Z_to_bv 64 RATP ->
    a0 = Z_to_bv 64 n -> 0 <= n < 2^32 ->
    implM psegs (raw_malloc n) s (rmalloc_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc s LB n lo B m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrU.f_malloc) fc None m (seg_rom psegs)).

  (** the hook's 64-bit product of two uInts: slli 32 both, mulhu *)
  Lemma mulhu32 : forall x y, 0 <= x < 2^32 -> 0 <= y < 2^32 ->
    Z.shiftr (Z.land (Z.shiftl x 32) 18446744073709551615 * Z.land (Z.shiftl y 32) 18446744073709551615) 64 = x * y.
  Proof.
    intros x y Hx Hy.
    change 18446744073709551615 with (Z.ones 64). rewrite !Z.land_ones by lia. rewrite !Z.shiftl_mul_pow2 by lia.
    rewrite Z.shiftr_div_pow2 by lia. rewrite !Z.mod_small by (split; nia).
    replace (x * 2 ^ 32 * (y * 2 ^ 32)) with (x * y * 2 ^ 64) by ring. rewrite Z.div_mul by lia. reflexivity.
  Qed.

  (** a byte cell is its first k bytes and the rest *)
  Lemma rw_cells_split_CB : forall (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc.MallocTree.mem) A n k bs, (k <= n)%nat ->
    rw_cells psegs m A [CB n bs] ->
    rw_cells psegs m A [CB k (firstn k bs)] /\ rw_cells psegs m (A + Z.of_nat k) [CB (n - k) (skipn k bs)].
  Proof.
    intros m A n k bs Hk H.
    assert (L : length bs = n) by (destruct H as [[[W _] _] _]; exact W).
    assert (R : rw_cells psegs m A ([CB k (firstn k bs)] ++ [CB (n - k) (skipn k bs)])).
    { eapply rw_cells_recast; [exact H| | |].
      - cbn. split; [rewrite length_firstn; lia|]. split; [rewrite length_skipn; lia| exact I].
      - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. apply firstn_skipn.
      - cbn [cells_size csize app]. lia. }
    apply (proj1 (rw_cells_app psegs m A _ _)) in R. destruct R as [R1 R2]. split; [exact R1|].
    cbn [cells_size csize Nat.add] in R2. rewrite Nat.add_0_r in R2. exact R2.
  Qed.

  Lemma outside_app_inv : forall W1 W2 x, outside (W1 ++ W2) x -> outside W1 x /\ outside W2 x.
  Proof.
    induction W1 as [|[l h] W IH]; intros W2 x H; cbn in *; [split; [exact I| exact H]|].
    destruct H as [H0 H]. apply IH in H. tauto.
  Qed.
  Lemma munch_app2 : forall W1 W2 (m1 m2 m3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc.MallocTree.mem), munch W1 m1 m2 -> munch W2 m2 m3 -> munch (W1 ++ W2) m1 m3.
  Proof. intros W1 W2 m1 m2 m3 H1 H2 x Hx. apply outside_app_inv in Hx as [O1 O2]. rewrite (H2 x O2). apply H1, O1. Qed.

  (** rpres from a munch whose windows miss every client address outside X *)
  Lemma rpres_of_munch : forall LB SP (X : Z -> Prop) W (m m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc.MallocTree.mem),
    munch W m m' -> wmono psegs m m' ->
    (forall a, 0 <= a < 2^64 -> rclient_addr LB SP a -> ~ X a -> outside W a) -> rpres LB SP X m m'.
  Proof.
    intros LB SP X W m m' MU WM H a Ha HC HX. split.
    - apply MU. rewrite wa_unsigned by lia. apply H; assumption.
    - intros W0. apply WM. exact W0.
  Qed.

  (** ** zfree *)
  (** free's contract, as DU/RMalloc_iface.rfree_stmt states it, at the table's entry: rfree_stmt itself once
      RFREE_SYM := AddrU.f_free (the laid B1 form) *)
  Hypothesis FREE' : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc.MallocTree.mem) (s : PState) (LB : list block) (p : bptr) (A n lo B : Z) (errv : word),
    RHEAP s LB m -> In (p, A, n) LB -> rauxv_ok m B -> bv_unsigned sp <= B ->
    stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - RFREE_STACK ->
    rw_cells psegs m (errno_addr tp) [C4 errv] -> mem_inv psegs m -> tp = Z_to_bv 64 RATP -> a0 = Z_to_bv 64 A ->
    implM psegs (raw_free p) s (rfree_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc s LB p lo B errv m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrU.f_free) fc None m (seg_rom psegs)).


  (** ** zalloc, denied: no model step *)
  Theorem zalloc_hook_denied_proof : zalloc_hook_denied.
  Proof.
    unfold zalloc_hook_denied. intros until errv. intros PRE HI HS HN BIT.
    destruct PRE as (HP & AEF & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & SP16 & TP & RAE & FRM & SCH & AN0 & AN1 & CFG).
    unfold HOOK_STACK_U in LOSP.
    destruct AEF as (AR & NC & EL & (rest & RL & EXT)).
    unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT. unfold RERRNO in ERR.
    pose proof (@ATOP_lo rc) as AL.   (* the stack lies far above every image address *)
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp); (AddrU.d_fa_n, AddrU.d_fa_n + 4)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    zstep. carve_frame 32%nat ST. zstep. zstep. zstep. zstep. zstep. zstep.
    match goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => destruct (fa_n_cell mm) as [fan FAN] end.
    zstep. zstep. zstep.
    zstep.   (* jal                *)
    eapply evt_cut.
    { eapply DENY; [exact AR | exact NC | exact EL | exact EXT | exact SCH | lia | apply sched_ext_ok; exact CFG | exact MI]. }
    cbv beta. intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & mD & E1 & MUD & WMD & MID & NCD).
    subst ms1.
    replace (ret_pc (Z_to_bv 64 (addr! (AddrU.f_fa_zalloc_hook + 0x2c))))
      with (Z_to_bv 64 (addr! (AddrU.f_fa_zalloc_hook + 0x2c))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
    unfold PAEF_BLOCK in MUD, NCD.
    assert (ST2 : stk psegs mD lo (bv_unsigned sp + -32)) by (eapply stk_transport_disjoint; [exact ST| exact MUD| exact WMD| cbn; lia]).
    assert (ERR2 : rw_cells psegs mD (addr! RERRNO) [C4 errv]) by (eapply rw_cells_transport; [exact ERR| exact MUD| exact WMD| cbn; lia]).
    assert (AR2 : rw_cells psegs mD (addr! PAEF_BLOCK) [C1 (Z_to_bv 8 1)]) by (eapply rw_cells_transport; [exact AR| exact MUD| exact WMD| cbn; lia]).
    match type of EL with rw_cells _ _ ?A ?cs =>
      assert (EL2 : rw_cells psegs mD A cs) by (eapply rw_cells_transport; [exact EL| exact MUD| exact WMD| cbn; lia]) end.
    match type of EXT with rw_cells _ _ ?A ?cs =>
      assert (EXT2 : rw_cells psegs mD A cs) by (eapply rw_cells_transport; [exact EXT| exact MUD| exact WMD| rewrite ?segUA11_cs_CB4096; cbn; lia]) end.
    pose proof (munch_app2 _ _ _ _ _ MU MUD) as MUA. pose proof (wmono_trans psegs _ _ _ WM WMD) as WMA.
    match type of FR0 with rw_cells _ _ ?A ?cs =>
      assert (FR2 : rw_cells psegs mD A cs) by (eapply rw_cells_transport; [exact FR0| exact MUD| exact WMD| cbn; lia]) end.
    rewrite BIT. cbn [Z.b2z].
    (* beqz not taken; li a0,0; j epilogue; restore; ret *)
    zstep. br_f Br. clear Br. zstep. zstep.
    zstep. zstep. zstep. release_frame FR2 ST2 (bv_unsigned sp). zstep.
    zstep.   (* ret *)
    apply evt_done.
    do 17 eexists.
    split; [reflexivity|]. split; [exact FRM|].
    split.
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MUA| exact WMA|].
      unfold rclient_write_ok, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP. cbn [app fst snd].
      constructor; [cbn [fst snd]; left; lia|]. constructor; [cbn [fst snd]; right; left; lia|].
      constructor; [cbn [fst snd]; right; left; lia| constructor]. }
    split.
    { unfold aef_cells, dd_tick. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n].
      split; [exact AR2|]. split; [exact NCD|]. split; [exact EL2|]. exists rest. split; [exact RL| exact EXT2]. }
    split; [exact MID|]. split; [exact ST2|]. split; [unfold RERRNO; exact ERR2|].
    split.
    { eapply rauxv_ok_frame; [exact AUX| exact MUA| exact WMA|]. unfold RAUXV_CELL. cbn [app fst snd].
      constructor; [cbn [fst snd]; lia|]. constructor; [cbn [fst snd]; lia|]. constructor; [cbn [fst snd]; lia| constructor]. }
    eapply rpres_of_munch; [exact MUA| exact WMA|].
    intros a Ha HC HX. unfold hook_X, PAEF_BLOCK in HX.
    cbn [outside app].
    destruct HC as [HSP|[[HIM HRS]|(b & Hb & Hr)]].
    + lia.
    + lia.
    + pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (R1 & R2 & R3 & R4 & R5). lia.
  Qed.

  (** ** zalloc, granted: one raw_malloc, the rest of the hook inside its post *)
  Theorem zalloc_hook_granted_proof : zalloc_hook_granted.
  Proof.
    unfold zalloc_hook_granted. intros until errv. intros PRE HI HS HN BIT.
    destruct PRE as (HP & AEF & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & SP16 & TP & RAE & FRM & SCH & AN0 & AN1 & CFG).
    apply implM_prefix'.
    unfold HOOK_STACK_U in LOSP.
    destruct AEF as (AR & NC & EL & (rest & RL & EXT)).
    unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT. unfold RERRNO in ERR.
    pose proof (@ATOP_lo rc) as AL.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp); (AddrU.d_fa_n, AddrU.d_fa_n + 4)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    zstep. carve_frame 32%nat ST. zstep. zstep. zstep. zstep. zstep. zstep.
    match goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => destruct (fa_n_cell mm) as [fan FAN] end.
    zstep. zstep. zstep.
    zstep.   (* jal                *)
    eapply evt_cut.
    { eapply DENY; [exact AR | exact NC | exact EL | exact EXT | exact SCH | lia | apply sched_ext_ok; exact CFG | exact MI]. }
    cbv beta. intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & mD & E1 & MUD & WMD & MID & NCD).
    subst ms1.
    replace (ret_pc (Z_to_bv 64 (addr! (AddrU.f_fa_zalloc_hook + 0x2c))))
      with (Z_to_bv 64 (addr! (AddrU.f_fa_zalloc_hook + 0x2c))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
    unfold PAEF_BLOCK in MUD, NCD.
    assert (ST2 : stk psegs mD lo (bv_unsigned sp + -32)) by (eapply stk_transport_disjoint; [exact ST| exact MUD| exact WMD| cbn; lia]).
    assert (ERR2 : rw_cells psegs mD (addr! RERRNO) [C4 errv]) by (eapply rw_cells_transport; [exact ERR| exact MUD| exact WMD| cbn; lia]).
    assert (AR2 : rw_cells psegs mD (addr! PAEF_BLOCK) [C1 (Z_to_bv 8 1)]) by (eapply rw_cells_transport; [exact AR| exact MUD| exact WMD| cbn; lia]).
    match type of EL with rw_cells _ _ ?A ?cs =>
      assert (EL2 : rw_cells psegs mD A cs) by (eapply rw_cells_transport; [exact EL| exact MUD| exact WMD| cbn; lia]) end.
    match type of EXT with rw_cells _ _ ?A ?cs =>
      assert (EXT2 : rw_cells psegs mD A cs) by (eapply rw_cells_transport; [exact EXT| exact MUD| exact WMD| rewrite ?segUA11_cs_CB4096; cbn; lia]) end.
    pose proof (munch_app2 _ _ _ _ _ MU MUD) as MUA. pose proof (wmono_trans psegs _ _ _ WM WMD) as WMA.
    match type of FR0 with rw_cells _ _ ?A ?cs =>
      assert (FR2 : rw_cells psegs mD A cs) by (eapply rw_cells_transport; [exact FR0| exact MUD| exact WMD| cbn; lia]) end.
    rewrite BIT. cbn [Z.b2z].
    (* beqz taken; slli; slli; mulhu; addi a0 = n + 32; jal                     ; [there] j malloc *)
    zstep. br_t Br. clear Br.
    zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite !(mulhu32 size items) by lia.
    apply evt_done.
    set (RQ := req_fa items size).
    set (SP' := Z_to_bv 64 (bv_unsigned sp + -32)).
    assert (HQ : 0 <= RQ < 2^32) by (unfold RQ, req_fa; unfold HOOK_HDR in HN; nia).
    assert (USP : bv_unsigned SP' = bv_unsigned sp - 32) by (unfold SP'; rewrite unsigned_lit by lia; lia).
    (* the heap, the auxv cell and errno at mD, for malloc's precondition *)
    assert (HPD : RHEAP st LB mD).
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MUA| exact WMA|].
      unfold rclient_write_ok, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP. cbn [app fst snd].
      constructor; [cbn [fst snd]; left; lia|]. constructor; [cbn [fst snd]; right; left; lia|].
      constructor; [cbn [fst snd]; right; left; lia| constructor]. }
    assert (AUXD : rauxv_ok mD ab).
    { eapply rauxv_ok_frame; [exact AUX| exact MUA| exact WMA|]. unfold RAUXV_CELL. cbn [app fst snd].
      constructor; [cbn [fst snd]; lia|]. constructor; [cbn [fst snd]; lia|]. constructor; [cbn [fst snd]; lia| constructor]. }
    eapply implM_mono.
    { eapply (MALLOC' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ st LB RQ lo ab errv).
      + exact HPD.
      + exact AUXD.
      + lia.
      + rewrite USP. exact ST2.
      + exact ATL.
      + rewrite USP. unfold RMALLOC_STACK. lia.
      + rewrite TP. unfold errno_addr, RATP. rewrite unsigned_lit by lia. exact ERR2.
      + exact MID.
      + exact TP.
      + unfold RQ, req_fa. f_equal. lia.
      + exact HQ. }
    cbv beta. intros r s' ms' PO. destruct r as [q|]; [| exact I].
    destruct PO as (t0m & t1m & t2m & a0m & a1m & a2m & a3m & a4m & a5m & a6m & a7m & t3m & t4m & t5m & t6m & m2 & errv2
                    & EMS & MI2 & ST3 & ERR3 & AUX2 & HPR & FAE & SOE & RR).
    destruct RR as (A & junk2 & EA0 & BR & HEAP2 & BLK & _).
    subst ms' a0m.
    pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
    replace (ret_pc (Z_to_bv 64 (addr! (AddrU.f_fa_zalloc_hook + 0x4c)))) with (Z_to_bv 64 (addr! (AddrU.f_fa_zalloc_hook + 0x4c))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
    rewrite USP in HPR. unfold SP' in *.
    match type of FR2 with rw_cells _ _ ?FA ?cs =>
      assert (FR3 : rw_cells psegs m2 FA cs) by (eapply rheap_pres_rw_cells; [exact HPR| exact FR2| left; lia]) end.
    rewrite USP in ST3.
    (* errno (malloc's) as a numeral; the     cells across malloc (client statics, so rheap_pres keeps them) *)
    assert (ERR3' : rw_cells psegs m2 (addr! RERRNO) [C4 errv2]).
    { rewrite TP in ERR3. unfold errno_addr in ERR3. rewrite unsigned_lit in ERR3 by (unfold RATP; lia).
      unfold RATP in ERR3. exact ERR3. }
    clear ERR3.
    assert (AR3 : rw_cells psegs m2 (addr! PAEF_BLOCK) [C1 (Z_to_bv 8 1)])
      by (eapply rheap_pres_rw_cells; [exact HPR| exact AR2| right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia]).
    match type of NCD with rw_cells _ _ ?X ?cs => assert (NC3 : rw_cells psegs m2 X cs)
      by (eapply rheap_pres_rw_cells; [exact HPR| exact NCD| right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia]) end.
    match type of EL2 with rw_cells _ _ ?X ?cs => assert (EL3 : rw_cells psegs m2 X cs)
      by (eapply rheap_pres_rw_cells; [exact HPR| exact EL2| right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia]) end.
    match type of EXT2 with rw_cells _ _ ?X ?cs => assert (EXT3 : rw_cells psegs m2 X cs)
      by (eapply rheap_pres_rw_cells; [exact HPR| exact EXT2| rewrite ?segUA11_cs_CB4096; right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia]) end.
    pose proof (munch_refl [(A, A + 8)] m2) as MU2. pose proof (wmono_refl psegs m2) as WM2.
    (* beqz a0 (A > 0); andi a1,a0,15; bnez (A 16-aligned) *)
    zstep. br_f Br. clear Br. zstep. zstep. rewrite (land15_mod16 A) by lia. br_f G1. clear G1.
    apply rw_cells_split_CB with (k := 8%nat) in BLK; [| unfold RQ, req_fa in *; lia].
    destruct BLK as [HDR BODY].
    assert (RQ32 : 32 <= RQ) by (unfold RQ, req_fa; nia).
    (* the granted memory: the block past its 32-byte header *)
    assert (IS0 : 0 <= items * size) by nia.
    apply rw_cells_split_CB with (k := 24%nat) in BODY; [| unfold RQ, req_fa in *; lia].
    destruct BODY as [_ BODY].
    replace (A + Z.of_nat 8 + Z.of_nat 24) with (A + 32) in BODY by lia.
    replace (Z.to_nat RQ - 8 - 24)%nat with (Z.to_nat (items * size)) in BODY by (unfold RQ, req_fa; lia).
    zstep. zstep.   (* li a1,-32 ; sd s0,0(a0): the header *)
    (* bgeu a0,a1 (A < 2^64 - 32: no trap); addi a0,a0,32; epilogue; ret *)
    zstep. br_f G2. clear G2. zstep.
    zstep. zstep. zstep. release_frame FR3 ST3 (bv_unsigned sp). zstep.
    zstep.
    apply evt_done.
    do 17 eexists. exists errv2, A.
    split; [reflexivity|]. split; [exact FRM|].
    split.
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HEAP2| exact MU2| exact WM2|].
      constructor; [| constructor]. unfold rclient_write_ok. right; right. exists (q, A, RQ).
      split; [left; reflexivity| cbn; lia]. }
    split; [exact SOE|].
    split; [rewrite Z.mul_comm; exact HDR|].
    split; [eexists; unfold HOOK_HDR; exact BODY|].
    split.
    { unfold aef_cells, dd_tick. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n].
      split; [exact AR3|]. split; [exact NC3|]. split; [exact EL3|]. exists rest. split; [exact RL| exact EXT3]. }
    split; [exact MI2|]. split; [exact ST3|]. split; [unfold RERRNO; exact ERR3'|].
    split.
    { eapply rauxv_ok_frame; [exact AUX2| exact MU2| exact WM2|]. unfold RAUXV_CELL.
      constructor; [cbn [fst snd]; lia| constructor]. }
    eapply rpres_trans.
    { eapply rpres_of_munch; [exact MUA| exact WMA|].
      intros a Ha HC HX. unfold hook_X, PAEF_BLOCK in HX.
      cbn [outside app].
      destruct HC as [HSP|[[HIM HRS]|(b & Hb & Hr)]].
      - lia.
      - lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (R1 & R2 & R3 & R4 & R5). lia. }
    eapply rpres_trans.
    { intros a Ha HC HX. apply HPR; [exact Ha|].
      destruct HC as [HSP|[HIM|HB]]; [left; lia| right; left; exact HIM| right; right; exact HB]. }
    eapply rpres_of_munch; [exact MU2| exact WM2|].
    intros a Ha HC HX. cbn [outside]. split; [| exact I].
    destruct HC as [HSP|[[HIM HRS]|(b & Hb & Hr)]].
    + lia.
    + lia.
    + pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HEAP2) as ND. cbn in ND.
      apply List.NoDup_cons_iff in ND. destruct ND as [NI ND'].
      assert (NE : blk_id (q, A, RQ) <> blk_id b).
      { intros E0. apply NI. apply in_map_iff. exists b. split; [symmetry; exact E0| exact Hb]. }
      pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HEAP2 (or_introl eq_refl) (or_intror Hb) NE) as DJ.
      cbn in DJ. lia.
  Qed.

  (** ** zfree: one raw_free (the hook tail-calls free) *)
  Theorem zfree_hook_raw_proof : zfree_hook_raw.
  Proof.
    unfold zfree_hook_raw. intros until n. intros HP IN ERR AUX MI ST ATL LOSP SPAB AB TP.
    assert (RG : rblock_range A n) by (apply (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (p, A, n) HP IN)).
    destruct RG as (RA1 & RA2 & RA3 & RA4 & RA5).
    apply implM_prefix'.
    unfold HOOK_HDR in *. unfold HOOK_STACK_U in LOSP.
    pose proof (@ATOP_lo rc) as AL.
    (* beqz a1; li a0,32; beq a1,a0; li a0,31; bgeu a0,a1; addi a0,a1,-32; j free *)
    zstep. br_f B1. clear B1. zstep. zstep. br_f B2. clear B2. zstep. zstep. br_f B3. clear B3. zstep. zstep.
    apply evt_done.
    eapply implM_mono.
    { eapply (FREE' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ st LB p A n lo ab errv).
      + exact HP.
      + exact IN.
      + exact AUX.
      + lia.
      + exact ST.
      + exact ATL.
      + unfold RFREE_STACK. lia.
      + rewrite TP. unfold errno_addr, RATP. rewrite unsigned_lit by lia. exact ERR.
      + exact MI.
      + exact TP.
      + reflexivity. }
    cbv beta. intros [] s' ms' PO.
    destruct PO as (t0m & t1m & t2m & a0m & a1m & a2m & a3m & a4m & a5m & a6m & a7m & t3m & t4m & t5m & t6m & m2
                    & EMS & MI2 & ST2 & ERR2 & AUX2 & HPR & FAE & SOE & HEAP2).
    subst ms'.
    do 16 eexists.
    split; [reflexivity|]. split; [exact HEAP2|]. split; [exact SOE|].
    split; [exact MI2|]. split; [exact ST2|].
    split.
    { rewrite TP in ERR2. unfold errno_addr in ERR2. rewrite unsigned_lit in ERR2 by (unfold RATP; lia).
      unfold RATP in ERR2. exact ERR2. }
    split; [exact AUX2|].
    intros a Ha HC _. apply HPR; [exact Ha| exact HC].
  Qed.
End P.

(** ** The three steps, from malloc's and free's contracts (assembly discharges MALLOC / FREE) *)
Section Discharge.
  Context {rc : runConstT}.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis FREE : rfree_stmt.

  (** needs neither *)
  Theorem zalloc_hook_denied_ok : zalloc_hook_denied.
  Proof. exact zalloc_hook_denied_proof. Qed.

  Theorem zalloc_hook_granted_ok : zalloc_hook_granted.
  Proof. apply zalloc_hook_granted_proof. intros. unfold rmalloc_stmt in MALLOC. eapply MALLOC; eassumption. Qed.

  Theorem zfree_hook_raw_ok : zfree_hook_raw.
  Proof. apply zfree_hook_raw_proof. intros. unfold rfree_stmt in FREE. eapply FREE; eassumption. Qed.
End Discharge.
