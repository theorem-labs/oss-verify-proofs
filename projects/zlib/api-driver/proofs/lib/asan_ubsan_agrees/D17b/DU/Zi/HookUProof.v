(*                                   's placed       text (md5               re-point with DU.-qualified RMalloc_ifaceP
   names) plus ONLY the     fix of         's 16248042: the three EXT range goals first change the CB 4096 size to 4096
   before cbn (was about 11 s per sentence). *)
(** * DU/Zi/HookUProof: the proofs of HookU's two hook contracts (pc-inflate, Part D ruling A).
    [zalloc_hookU_ok : zalloc_hookU garb] and [zfree_hookU_ok : zfree_hookU garb] (HookU r5, for every allocation oracle
    garb: the walks never read it), from malloc's and free's
    contracts (RMalloc_iface.rmalloc_stmt / rfree_stmt, Section hypotheses as in the kit's RF_main_*; discharged at
    assembly by RF_malloc_spec / RF_free_spec) and the proved                                 
    Section P walks dsl.c's two hooks with the callee contracts as hypotheses at the table's entries (DENY = the
    statement of                    , MALLOC' / FREE' = rmalloc_stmt / rfree_stmt at AddrU.f_malloc / AddrU.f_free);
    Section Discharge instantiates them.
    Table form: addresses are AddrU names (parsing-only abbreviations) and [addr! (..)] for inner pcs; no build literal
    in the text, so the file re-checks per build. *)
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
From stdpp Require list_basics.   (* filter_cons_True / _False, by full name (lb_remove filters with stdpp's filter) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import HookU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.   (* rw_cells_app *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require F_allocinj_sched.   (*                    , qualified *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section P.
  Context {rc : runConstT}.
  Variable garb : Z -> Z -> Z.
  (** U_zalloc's helpers (DU/Sp/U_zalloc.v, not built here), at T = zt, H = zobj *)
  Lemma implM_prefix' : forall {A} (c : Monad.M PState A) s Q ms,
    evt psegs (fun ms' => implM psegs c s Q ms') ms -> implM psegs c s Q ms.
  Proof. intros A c s Q ms H0. eapply implM_evt; [exact H0|]. intros ms' H'; exact H'. Qed.
  Lemma implM_getD' : forall {A} (f : dstate bptr DslZlib.zt DslZlib.zobj -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PState bptr DslZlib.zt DslZlib.zobj A) d s Q ms,
    implM psegs (f d d) s Q ms -> implM psegs (bindD getD f d) s Q ms.
  Proof.
    intros A f d s Q ms H0. unfold bindD, getD.
    eapply implM_bind with (Q1 := fun a s' ms' => a = (d, d) /\ s' = s /\ ms' = ms).
    - apply implM_ret. apply evt_done. auto.
    - intros a s' ms' (-> & -> & ->). cbn [fst snd]. exact H0.
  Qed.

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

  (** the                contract, as                                    states it, at the table's entry (discharged at
      assembly by the B1-converted lemma) *)
  Definition deny_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (bits n : Z) (ext : list Z) (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc.MallocTree.mem) : machine_state -> Prop :=
    fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (Z.b2z (DslState.aef_bit bits ext n))) a1 a2 a3 a4 a5 a6 a7
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom psegs)
      /\ munch [(PAEF_BLOCK + 8, PAEF_BLOCK + 12)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ rw_cells psegs m' (PAEF_BLOCK + 4) [C4 (Z_to_bv 64 bits); C4 (Z_to_bv 64 (DslBytes.m32 (n + 1)))].
  Hypothesis DENY : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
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

  #[local] Abbreviation MDZ := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PState bptr DslZlib.zt DslZlib.zobj).
  (** [ret tt ;;; X] at d is X at d *)
  Lemma implM_ret_then : forall {B} (X : unit -> MDZ B) d s Q ms,
    implM psegs (X tt d) s Q ms -> implM psegs (bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret tt) X d) s Q ms.
  Proof.
    intros B X d s Q ms H0.
    eapply implMD_bind with (Q1 := fun p s' ms' => p = (tt, d) /\ s' = s /\ ms' = ms).
    - apply implMD_ret. apply evt_done. auto.
    - intros a d' s' ms' (E & -> & ->). inversion E; subst. exact H0.
  Qed.
  (** [modify f ;;; ret b] at d (U_zalloc's implM_modify_ret) *)
  Lemma implM_modify_ret' : forall {B} (f : dstate bptr DslZlib.zt DslZlib.zobj -> dstate bptr DslZlib.zt DslZlib.zobj)
      (b : B) d s (Q : B * dstate bptr DslZlib.zt DslZlib.zobj -> PState -> machine_state -> Prop) ms,
    evt psegs (Q (b, f d) s) ms -> implM psegs (bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify f) (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret b) d) s Q ms.
  Proof.
    intros B f b d s Q ms H0. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret.
    eapply implMD_bind with (Q1 := fun p s' ms' => p = (tt, f d) /\ s' = s /\ ms' = ms).
    - apply implMD_modify. apply evt_done. auto.
    - intros a d' s' ms' (E & -> & ->). inversion E; subst. apply implMD_ret. exact H0.
  Qed.

  Lemma sd_blocks_id : forall (d : dstate bptr DslZlib.zt DslZlib.zobj), sd_blocks d (d_blocks d) = d.
  Proof. intros []; reflexivity. Qed.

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

  Theorem zalloc_hookU_proof : zalloc_hookU garb.
  Proof.
    unfold zalloc_hookU. intros until errv. intros PRE HI HS HN.
    destruct PRE as (HP & LBL0 & AEF & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & SP16 & TP & RAE & FRM & SCH & AN0 & AN1 & CFG & IDS).
    unfold zliftD. apply implM_getD'.
    cbn [zalloc hooksD zg_tick zg_sched32 zg_cfg zg_log].
    apply implM_prefix'.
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
    (* move the facts at m1 to mD across               's munch (the tick cell only) *)
    unfold PAEF_BLOCK in MUD, NCD.
    assert (ST2 : stk psegs mD lo (bv_unsigned sp + -32)) by (eapply stk_transport_disjoint; [exact ST| exact MUD| exact WMD| cbn; lia]).
    assert (ERR2 : rw_cells psegs mD (addr! RERRNO) [C4 errv]) by (eapply rw_cells_transport; [exact ERR| exact MUD| exact WMD| cbn; lia]).
    assert (AR2 : rw_cells psegs mD (addr! PAEF_BLOCK) [C1 (Z_to_bv 8 1)]) by (eapply rw_cells_transport; [exact AR| exact MUD| exact WMD| cbn; lia]).
    match type of EL with rw_cells _ _ ?A ?cs =>
      assert (EL2 : rw_cells psegs mD A cs) by (eapply rw_cells_transport; [exact EL| exact MUD| exact WMD| cbn; lia]) end.
    match type of EXT with rw_cells _ _ ?A ?cs =>
      assert (EXT2 : rw_cells psegs mD A cs) by (eapply rw_cells_transport; [exact EXT| exact MUD| exact WMD| match goal with |- context [Z.of_nat (cells_size ?cs0)] => change (Z.of_nat (cells_size cs0)) with 4096 end; cbn; lia]) end.
    pose proof (munch_app2 _ _ _ _ _ MU MUD) as MUA. pose proof (wmono_trans psegs _ _ _ WM WMD) as WMA.
    match type of FR0 with rw_cells _ _ ?A ?cs =>
      assert (FR2 : rw_cells psegs mD A cs) by (eapply rw_cells_transport; [exact FR0| exact MUD| exact WMD| cbn; lia]) end.
    destruct (aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d)) eqn:BIT.
    - (* DENIED: beqz not taken; li a0,0; j epilogue; restore; ret *)
      cbn [Z.b2z].
      zstep. br_f Br. clear Br. zstep. zstep.
      zstep. zstep. zstep. release_frame FR2 ST2 (bv_unsigned sp). zstep.
      zstep.   (* ret *)
      apply evt_done.
      cbn [rev app zg_log replayD].
      apply implM_ret_then. apply implM_modify_ret'. apply evt_done.
      cbn [zg_tick].
      do 18 eexists. exists [], [].
      split; [reflexivity|]. split; [exact FRM|].
      split; [cbn [app]; rewrite sd_blocks_id; reflexivity|].
      split; [split; reflexivity|]. split; [exact I|].
      split.
      { cbn [app]. eapply DU.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MUA| exact WMA|].
        unfold rclient_write_ok, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP. cbn [app fst snd].
        constructor; [cbn [fst snd]; left; lia|]. constructor; [cbn [fst snd]; right; left; lia|].
        constructor; [cbn [fst snd]; right; left; lia| constructor]. }
      split; [reflexivity|]. split; [intros ? []|].
      split.
      { unfold aef_cells. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n].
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
      + pose proof (DU.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (R1 & R2 & R3 & R4 & R5). lia.
    - (* GRANTED: beqz taken; slli; slli; mulhu; addi a0 = n + 32; jal                     ; [there] j malloc *)
      cbn [Z.b2z].
      zstep. br_t Br. clear Br.
      zstep. zstep. zstep. zstep. zstep. zstep.
      rewrite !(mulhu32 size items) by lia.
      apply evt_done.
      cbn [rev app zg_log replayD].
      set (RQ := req_fa items size).
      set (SP' := Z_to_bv 64 (bv_unsigned sp + -32)).
      assert (HQ : 0 <= RQ < 2^32) by (unfold RQ, req_fa; unfold HOOK_HDR in HN; nia).
      assert (USP : bv_unsigned SP' = bv_unsigned sp - 32) by (unfold SP'; rewrite unsigned_lit by lia; lia).
      (* the heap, the auxv cell and errno at mD, for malloc's precondition *)
      assert (HPD : RHEAP st (LB ++ LBL) mD).
      { eapply DU.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MUA| exact WMA|].
        unfold rclient_write_ok, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP. cbn [app fst snd].
        constructor; [cbn [fst snd]; left; lia|]. constructor; [cbn [fst snd]; right; left; lia|].
        constructor; [cbn [fst snd]; right; left; lia| constructor]. }
      assert (AUXD : rauxv_ok mD ab).
      { eapply rauxv_ok_frame; [exact AUX| exact MUA| exact WMA|]. unfold RAUXV_CELL. cbn [app fst snd].
        constructor; [cbn [fst snd]; lia|]. constructor; [cbn [fst snd]; lia|]. constructor; [cbn [fst snd]; lia| constructor]. }
      eapply implMD_bind with (Q1 := fun pr s' ms' => exists q,
        rmalloc_post (Z_to_bv 64 (addr! (AddrU.f_fa_zalloc_hook + 0x4c))) SP' gp tp (Z_to_bv 64 (size * items)) (Z_to_bv 64 (Z.shiftl items 32))
                     s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc st (LB ++ LBL) RQ lo ab mD (Some q) s' ms'
        /\ snd pr = sd_blocks d ((Z.to_N (d_alloc_n d), (q, RQ)) :: d_blocks d)).
      { eapply implMD_bind with (Q1 := fun pr s' ms' =>
          rmalloc_post (Z_to_bv 64 (addr! (AddrU.f_fa_zalloc_hook + 0x4c))) SP' gp tp (Z_to_bv 64 (size * items)) (Z_to_bv 64 (Z.shiftl items 32))
                       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc st (LB ++ LBL) RQ lo ab mD (fst pr) s' ms' /\ snd pr = d).
        { eapply implMD_liftP.
          - eapply (MALLOC' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ st (LB ++ LBL) RQ lo ab errv).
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
            + exact HQ.
          - intros a s' ms' PO. apply evt_done. split; [exact PO| reflexivity]. }
        cbv beta. intros r d' s' ms' [PO E]. cbn [fst snd] in PO, E. subst d'.
        destruct r as [q|]; [| apply implMD_unr].
        apply implM_modify_ret'. apply evt_done. exists q. split; [exact PO| reflexivity]. }
      cbv beta. intros u d' s' ms' (q & PO & E).
      destruct PO as (t0m & t1m & t2m & a0m & a1m & a2m & a3m & a4m & a5m & a6m & a7m & t3m & t4m & t5m & t6m & m2 & errv2
                      & EMS & MI2 & ST3 & ERR3 & AUX2 & HPR & FAE & SOE & RR).
      destruct RR as (A & junk2 & EA0 & BR & HEAP2 & BLK & _).
      subst ms' a0m. cbn [snd] in E. subst d'.
      pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
      apply implM_prefix'.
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
        by (eapply rheap_pres_rw_cells; [exact HPR| exact EXT2| right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; match goal with |- context [Z.of_nat (cells_size ?cs0)] => change (Z.of_nat (cells_size cs0)) with 4096 end; cbn; lia]) end.
      pose proof (munch_refl [(A, A + 8)] m2) as MU2. pose proof (wmono_refl psegs m2) as WM2.
      (* beqz a0 (A > 0); andi a1,a0,15; bnez (A 16-aligned) *)
      zstep. br_f Br. clear Br. zstep. zstep. rewrite (land15_mod16 A) by lia. br_f G1. clear G1.
      apply rw_cells_split_CB with (k := 8%nat) in BLK; [| unfold RQ, req_fa in *; lia].
      destruct BLK as [HDR BODY].
      assert (RQ32 : 32 <= RQ) by (unfold RQ, req_fa; nia).
      (* the granted memory: the block past its 32-byte header (r4) *)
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
      apply evt_done. apply implM_modify_ret'. apply evt_done.
      cbn [zg_tick].
      do 18 eexists. exists [(Z.to_N (d_alloc_n d), (q, RQ))], [(q, A, RQ)].
      split; [reflexivity|]. split; [exact FRM|].
      split; [reflexivity|].
      split; [split; [reflexivity| exists q; reflexivity]|].
      split; [cbn; split; [reflexivity| split; [reflexivity| exact I]]|].
      split.
      { cbn [app]. apply RHEAP_perm with (LB := (q, A, RQ) :: LB ++ LBL); [| apply Permutation.Permutation_middle].
        eapply DU.RMalloc_ifaceP.RHEAP_frame_proof; [exact HEAP2| exact MU2| exact WM2|].
        constructor; [| constructor]. unfold rclient_write_ok. right; right. exists (q, A, RQ).
        split; [left; reflexivity| cbn; lia]. }
      split; [exact SOE|].
      split; [intros blk [E0|[]]; subst blk; cbn [blk_addr fst snd];
              split; [rewrite Z.mul_comm; exact HDR| eexists; unfold HOOK_HDR; exact BODY]|].
      split.
      { unfold aef_cells. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n sd_blocks].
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
        - pose proof (DU.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (R1 & R2 & R3 & R4 & R5). lia. }
      eapply rpres_trans.
      { intros a Ha HC HX. apply HPR; [exact Ha|].
        destruct HC as [HSP|[HIM|HB]]; [left; lia| right; left; exact HIM| right; right; exact HB]. }
      eapply rpres_of_munch; [exact MU2| exact WM2|].
      intros a Ha HC HX. cbn [outside]. split; [| exact I].
      destruct HC as [HSP|[[HIM HRS]|(b & Hb & Hr)]].
      + lia.
      + lia.
      + pose proof (DU.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HEAP2) as ND. cbn in ND.
        apply List.NoDup_cons_iff in ND. destruct ND as [NI ND'].
        assert (NE : blk_id (q, A, RQ) <> blk_id b).
        { intros E0. apply NI. apply in_map_iff. exists b. split; [symmetry; exact E0| exact Hb]. }
        pose proof (DU.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HEAP2 (or_introl eq_refl) (or_intror Hb) NE) as DJ.
        cbn in DJ. lia.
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

  (** the block list after a free, against the D-state's table (DU/RDriver_facts' lemmas, not built here) *)
  Lemma bptr_eqb_true : forall p q, bptr_eqb p q = true -> p = q.
  Proof.
    intros [[r o] z] [[r' o'] z'] H. unfold bptr_eqb, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Malloc.aptr_eqb in H. cbn in H.
    apply andb_true_iff in H. destruct H as [H1 H2]. apply andb_true_iff in H1. destruct H1 as [H0 H1].
    apply N.eqb_eq in H0. apply Z.eqb_eq in H1. apply Z.eqb_eq in H2. subst. reflexivity.
  Qed.
  Lemma bptr_eqb_self : forall p, bptr_eqb p p = true.
  Proof. intros [[r o] z]. unfold bptr_eqb, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Malloc.aptr_eqb. cbn. rewrite N.eqb_refl, !Z.eqb_refl. reflexivity. Qed.
  Lemma lb_remove_cons_keep : forall p b L, blk_id b <> p -> lb_remove p (b :: L) = b :: lb_remove p L.
  Proof.
    intros p b L NE. unfold lb_remove. rewrite stdpp.list_basics.list.filter_cons_True; [reflexivity|].
    cbv beta. destruct (bptr_eqb (blk_id b) p) eqn:E; [apply bptr_eqb_true in E; contradiction| exact I].
  Qed.
  Lemma lb_remove_cons_drop : forall p b L, blk_id b = p -> lb_remove p (b :: L) = lb_remove p L.
  Proof.
    intros p b L <-. unfold lb_remove. rewrite stdpp.list_basics.list.filter_cons_False; [reflexivity|].
    cbv beta. rewrite bptr_eqb_self. cbn [negb Is_true]. intros [].
  Qed.
  Lemma lb_remove_notin' : forall p L, ~ In p (map blk_id L) -> lb_remove p L = L.
  Proof.
    intros p L. induction L as [|b L IH]; intros H; [reflexivity|].
    cbn [map In] in H. rewrite lb_remove_cons_keep by (intros E; apply H; left; exact E).
    rewrite IH; [reflexivity| intros H'; apply H; right; exact H'].
  Qed.
  Lemma lb_remove_app : forall p L1 L2, lb_remove p (L1 ++ L2) = lb_remove p L1 ++ lb_remove p L2.
  Proof.
    intros p L1 L2. induction L1 as [|b L1 IH]; [reflexivity|].
    cbn [app]. destruct (bptr_eqb (blk_id b) p) eqn:E.
    - apply bptr_eqb_true in E. rewrite !lb_remove_cons_drop by exact E. exact IH.
    - assert (NE : blk_id b <> p) by (intros E'; rewrite E', bptr_eqb_self in E; discriminate).
      rewrite !lb_remove_cons_keep by exact NE. rewrite IH. reflexivity.
  Qed.
  Lemma nodup_app_split {X} : forall (l1 l2 : list X), List.NoDup (l1 ++ l2) -> List.NoDup l2 /\ (forall x, In x l1 -> ~ In x l2).
  Proof.
    induction l1 as [|y l1 IH]; intros l2 H; cbn in H.
    - split; [exact H| intros x []].
    - apply List.NoDup_cons_iff in H. destruct H as [NI H]. destruct (IH l2 H) as [N2 D]. split; [exact N2|].
      intros x [<-|Hx] Hx2; [apply NI, in_or_app; right; exact Hx2| exact (D x Hx Hx2)].
  Qed.
  Lemma bmap_facts : forall bl LBL b blk, lbl_rel bl LBL -> bmap bl LBL b = Some blk ->
    blk_lookup b bl = Some (blk_id blk, blk_size blk) /\ In blk LBL.
  Proof.
    induction bl as [|[b' [p n]] bl IH]; intros [|blk0 LBL] b blk HR HB; cbn in HR, HB; try discriminate; try contradiction.
    destruct HR as (E1 & E2 & HR). cbn [blk_lookup].
    destruct (b' =? b)%N eqn:EB.
    - injection HB as <-. subst p n. split; [reflexivity| left; reflexivity].
    - destruct (IH LBL b blk HR HB) as [L I]. split; [exact L| right; exact I].
  Qed.
  Lemma lbl_rel_remove : forall bl LBL b blk, lbl_rel bl LBL -> List.NoDup (map blk_id LBL) -> bmap bl LBL b = Some blk ->
    lbl_rel (blk_remove b bl) (lb_remove (blk_id blk) LBL).
  Proof.
    induction bl as [|[b' [p n]] bl IH]; intros [|blk0 LBL] b blk HR ND HB; cbn in HR, HB; try discriminate; try contradiction.
    destruct HR as (E1 & E2 & HR). cbn [map] in ND. apply List.NoDup_cons_iff in ND. destruct ND as [NI ND].
    cbn [blk_remove]. destruct (b' =? b)%N eqn:EB.
    - injection HB as <-. rewrite lb_remove_cons_drop by reflexivity. rewrite lb_remove_notin' by exact NI. exact HR.
    - destruct (bmap_facts _ _ _ _ HR HB) as [_ I].
      rewrite lb_remove_cons_keep by (intros E; apply NI; rewrite E; apply in_map; exact I).
      cbn [lbl_rel]. split; [exact E1|]. split; [exact E2|]. apply IH; assumption.
  Qed.
  Lemma sd_alloc_n_self : forall (d : dstate bptr DslZlib.zt DslZlib.zobj) X, sd_alloc_n (sd_blocks d X) (d_alloc_n d) = sd_blocks d X.
  Proof. intros [] X; reflexivity. Qed.

  Theorem zfree_hookU_proof : zfree_hookU garb.
  Proof.
    unfold zfree_hookU. intros until blk. intros PRE BM.
    destruct PRE as (HP & LBL0 & AEF & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & SP16 & TP & RAE & FRM & SCH & AN0 & AN1 & CFG & IDS).
    pose proof (DU.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. rewrite map_app in ND.
    apply nodup_app_split in ND. destruct ND as [ND2 DJ].
    destruct (bmap_facts _ _ _ _ LBL0 BM) as [LK IN].
    pose proof (lbl_rel_remove _ _ _ _ LBL0 ND2 BM) as LR'.
    destruct blk as [[p A] n]. cbn [blk_id blk_size blk_addr fst snd] in LK, LR' |- *.
    assert (RG : rblock_range A n).
    { apply (DU.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (p, A, n) HP). apply in_or_app. right. exact IN. }
    destruct RG as (RA1 & RA2 & RA3 & RA4 & RA5).
    assert (NIL : ~ In p (map blk_id LB)).
    { intros H0. apply (DJ p H0). apply in_map_iff. exists (p, A, n). split; [reflexivity| exact IN]. }
    unfold zliftD. apply implM_getD'.
    cbn [zfree hooksD zg_tick zg_sched32 zg_cfg zg_log].
    apply implM_prefix'.
    unfold HOOK_HDR in *. unfold HOOK_STACK_U in LOSP.
    pose proof (@ATOP_lo rc) as AL.
    (* beqz a1; li a0,32; beq a1,a0; li a0,31; bgeu a0,a1; addi a0,a1,-32; j free *)
    zstep. br_f B1. clear B1. zstep. zstep. br_f B2. clear B2. zstep. zstep. br_f B3. clear B3. zstep. zstep.
    apply evt_done.
    cbn [rev app zg_log replayD].
    eapply implMD_bind with (Q1 := fun pr s' ms' =>
      rfree_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc st (LB ++ LBL) p lo ab errv m tt s' ms'
      /\ snd pr = sd_blocks d (blk_remove b (d_blocks d))).
    { apply implM_getD'. rewrite LK. cbn beta iota.
      eapply implMD_bind with (Q1 := fun pr s' ms' =>
        rfree_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc st (LB ++ LBL) p lo ab errv m tt s' ms'
        /\ snd pr = d).
      { eapply implMD_liftP.
        - eapply (FREE' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ st (LB ++ LBL) p A n lo ab errv).
          + exact HP.
          + apply in_or_app. right. exact IN.
          + exact AUX.
          + lia.
          + exact ST.
          + exact ATL.
          + unfold RFREE_STACK. lia.
          + rewrite TP. unfold errno_addr, RATP. rewrite unsigned_lit by lia. exact ERR.
          + exact MI.
          + exact TP.
          + reflexivity.
        - intros [] s' ms' PO. apply evt_done. split; [exact PO| reflexivity]. }
      cbv beta. intros [] d' s' ms' [PO E]. cbn [snd] in E. subst d'.
      apply implM_modify_ret'. apply evt_done. split; [exact PO| reflexivity]. }
    cbv beta. intros u d' s' ms' (PO & E). cbn [snd] in E. subst d'.
    destruct PO as (t0m & t1m & t2m & a0m & a1m & a2m & a3m & a4m & a5m & a6m & a7m & t3m & t4m & t5m & t6m & m2
                    & EMS & MI2 & ST2 & ERR2 & AUX2 & HPR & FAE & SOE & HEAP2).
    subst ms'.
    apply implM_modify_ret'. apply evt_done.
    cbn [zg_tick]. rewrite sd_alloc_n_self.
    rewrite lb_remove_app, (lb_remove_notin' p LB NIL) in HPR, HEAP2.
    do 19 eexists. exists (lb_remove p LBL).
    split; [reflexivity|]. split; [exact FRM|]. split; [reflexivity|]. split; [exact LR'|].
    split; [exact HEAP2|]. split; [exact SOE|].
    split.
    { destruct AEF as (AR & NC & EL & (rest & RL & EXT)). unfold aef_cells. cbn [d_sched32 d_alloc_n d_cfg sd_blocks].
      unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT |- *.
      split; [eapply rheap_pres_rw_cells; [exact HPR| exact AR| right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia]|].
      split; [eapply rheap_pres_rw_cells; [exact HPR| exact NC| right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia]|].
      split; [eapply rheap_pres_rw_cells; [exact HPR| exact EL| right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia]|].
      exists rest. split; [exact RL|].
      eapply rheap_pres_rw_cells; [exact HPR| exact EXT| right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; match goal with |- context [Z.of_nat (cells_size ?cs0)] => change (Z.of_nat (cells_size cs0)) with 4096 end; cbn; lia]. }
    split; [exact MI2|]. split; [exact ST2|].
    split.
    { rewrite TP in ERR2. unfold errno_addr in ERR2. rewrite unsigned_lit in ERR2 by (unfold RATP; lia).
      unfold RATP in ERR2. exact ERR2. }
    split; [exact AUX2|].
    intros a Ha HC _. apply HPR; [exact Ha| exact HC].
  Qed.
End P.

(** ** The contracts, from malloc's and free's (assembly discharges MALLOC / FREE) *)
Section Discharge.
  Context {rc : runConstT}.
  Variable garb : Z -> Z -> Z.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis FREE : rfree_stmt.

  Theorem zalloc_hookU_ok : zalloc_hookU garb.
  Proof.
    apply zalloc_hookU_proof.
    - intros. apply DU.F_allocinj_sched.aef_alloc_deny_spec with (rest := rest); assumption.
    - intros. unfold rmalloc_stmt in MALLOC. eapply MALLOC; eassumption.
  Qed.

  Theorem zfree_hookU_ok : zfree_hookU garb.
  Proof. apply zfree_hookU_proof. intros. unfold rfree_stmt in FREE. eapply FREE; eassumption. Qed.
End Discharge.
