(*        (seat of             )             A LABELLED TRIAL EDITION of the original tree's                         
   (        , the moved text): NOT THE ROW OWNER's EDITION (the Orig row is           's), UNREAD. FOR THE ORIGINAL
   (issued zlib 1.4, no patch 02) inflateCopy AT THE UBSan BUILD. FOUR PLACES DIFFER, each marked `      `: (1) ONE NEW
   PREMISE of copy_tail23, the issued code's no-trap condition (`in_codes S lc -> codes_lo S <= dc < codes_lo S +
   CODE_SIZE * (ENOUGH + 1)`); (2) the copy's distcode in its post is ZiCopyU.rebase_issued_dist S NS lc dc (the
   patched: rebase S NS dc); (3) the `intros` line names the premise; (4) the two calls lencode_step / distcode_step
   are ONE call of my ZiCopyWalkULem edition's lendist_step (+ 0x188 .. + 0x1f8); (5) on each of the two paths one
   line names the current memory m5 (the moved text relies on the stepper's own name, which the shorter walk
   shifts). Every other line is the moved text. *)
(** * DU/Zi/ZiCopyTailU: ZI_COPY_U G2 (pc-inflate,           ; mmap-port's P r2, gap G2, carried to U): a window's
    wbits may be up to 23 (srep_inf's isk_inv), not only 15. [copy_tail23] is ZiCopyWalkULem's [copy_tail] (inflateCopy
    from the first memcpy to the epilogue on the Z_OK paths) with that bound, and the three shift facts it and the walk
    use. The U twin of                    ZiCopyWalkULem is unchanged. NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateApi2.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From stdpp Require list_basics.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import HookU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require Import HookRawU ZiCopyU ZiCopyWalkU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require F_fmt_fp_lib Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.   (* rw_cells_app *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require F_memcpy.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require Import ZiCopyWalkULem.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                          speed (                step 1; proof only) *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section L23.
  Context {rc : runConstT}.
  (*                           speed (proof only): [plia] = lia first without the context's disjunctions, iffs and
     non-negation implications ([clear_disj], inside the side goal only), lia itself as the fallback *)
  Local Ltac clear_disj :=
    repeat match goal with
           | H : _ \/ _ |- _ => clear H
           | H : _ <-> _ |- _ => clear H
           | H : ?A -> ?B |- _ =>
               lazymatch B with False => fail | _ => idtac end;
               lazymatch type of A with Prop => idtac | _ => fail end;
               lazymatch type of B with Prop => idtac | _ => fail end;
               clear H
           end.
  Local Ltac plia := first [ solve [ clear_disj; lia ] | lia ].

  (** ZiCopyWalkULem's three shift facts, for wbits up to 23 *)
  Lemma sll_wbits23 : forall w, 0 <= w <= 23 -> Z.shiftl 1 (Z.land w 63) = 2^w.
  Proof.
    intros w H. change 63 with (Z.ones 6). rewrite Z.land_ones by lia. rewrite Z.mod_small by lia.
    apply Z.shiftl_1_l.
  Qed.

  Lemma shl32_pow23 : forall w, 0 <= w <= 23 -> shl32 1 w = 2^w.
  Proof.
    intros w H. unfold shl32, wrap32. rewrite Z.shiftl_1_l. change 4294967295 with (Z.ones 32).
    rewrite Z.land_ones by lia. apply Z.mod_small.
    assert (2^w <= 2^23) by (apply Z.pow_le_mono_r; lia). assert (0 < 2^w) by (apply Z.pow_pos_nonneg; lia). lia.
  Qed.

  Lemma sllw_pow23 : forall w, 0 <= w <= 23 -> bv_swrap 32 (Z.shiftl 1 (w mod 32)) = 2^w.
  Proof.
    intros w H. rewrite Z.mod_small by lia. rewrite Z.shiftl_1_l.
    assert (2^w <= 2^23) by (apply Z.pow_le_mono_r; lia). assert (0 < 2^w) by (apply Z.pow_pos_nonneg; lia).
    unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
    change (2 ^ Z.of_N 32) with (2^32). change (2 ^ 32 `div` 2) with (2^31).
    rewrite Z.mod_small by lia. lia.
  Qed.

  (** zlib 1.4 (                 ): ZiCopyWalkULem.copy_tail's text with the window bound wbits <= 23 (the 1.4
      window memcpy copies whave bytes, so no shift by wbits is left in the piece): inflateCopy from
      + 0x140 (dest's alignment test, where the window and the no-window paths meet) to + 0x118 (a0 := a1, the
      epilogue) on the Z_OK paths: the three memcpys, the copy's strm / lencode / distcode / next / window fields,
      dest's state field. s0 = the copy NS, s1 = the source state S, s2 = dst, s3 = the new window W (0 without one),
      s4 = src (8192 from + 0x160 on). The window memcpy copies whave bytes (1.3.1: 1 << wbits): the new window holds
      the source's first whave bytes, then its own *)
  Lemma copy_tail23 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (src dst S NS W win wbits whave mode lc dc nx za zf opq : Z)
      (z0 z1 dj b1 b2 b2' b3 b4 b5 body wb wbody : list byte),
      0 < src -> src + 112 <= 2^47 -> 0 < dst -> dst + 112 <= 2^47 -> dst mod 8 = 0 ->
      0 < S -> S + 7176 <= 2^47 -> 0 < NS -> NS + 7176 <= 2^47 -> NS mod 8 = 0 ->
      0 <= wbits < 2^32 -> S + 1384 <= nx <= S + 1384 + 5776 -> 0 <= lc < 2^64 -> 0 <= dc < 2^64 ->
      (*        (1): the issued code's no-trap condition (UBSan's guard on the distcode sum, + 0x1e8) *)
      (in_codes S lc -> codes_lo S <= dc < codes_lo S + CODE_SIZE * (ENOUGH + 1)) ->
      (W = 0 <-> win = 0) -> 0 <= W -> 0 <= win ->
      (* whave is read (`lwu a2,76(s1)`) only with a window, so its bound sits under W <> 0 (                 , r2: the
         walk's no-window path knows nothing about the whave cell) *)
      (W <> 0 -> 0 <= wbits <= 23 /\ W + 2^wbits <= 2^47 /\ win + 2^wbits <= 2^47 /\ 0 <= whave <= 2^wbits) ->
      (dst + 112 <= src \/ src + 112 <= dst) -> (dst + 112 <= S \/ S + 7176 <= dst) -> (dst + 112 <= NS \/ NS + 7176 <= dst) ->
      (NS + 7176 <= src \/ src + 112 <= NS) -> (NS + 7176 <= S \/ S + 7176 <= NS) ->
      (W <> 0 -> (dst + 112 <= win \/ win + 2^wbits <= dst) /\ (dst + 112 <= W \/ W + 2^wbits <= dst)
                 /\ (NS + 7176 <= win \/ win + 2^wbits <= NS) /\ (NS + 7176 <= W \/ W + 2^wbits <= NS)
                 /\ (W + 2^wbits <= S \/ S + 7176 <= W) /\ (W + 2^wbits <= win \/ win + 2^wbits <= W)) ->
      rw_cells psegs m src (zs_cells z0 S za zf opq z1) ->
      rw_cells psegs m S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5) ->
      rw_cells psegs m dst [CB 112 dj] -> rw_cells psegs m NS [CB (Z.to_nat 7176) body] ->
      (W <> 0 -> rw_cells psegs m win [CB (Z.to_nat (2^wbits)) wb] /\ rw_cells psegs m W [CB (Z.to_nat (2^wbits)) wbody]) ->
      mem_inv psegs m ->
      (forall (ra' t0' t1' t2' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
         munch (WALL dst NS W wbits) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
         (*        (2): the copy's distcode by the issued law *)
         rw_cells psegs m' NS (is_cells dst mode b1 wbits b2 whave b2' W b3 (rebase S NS lc) (rebase_issued_dist S NS lc dc) b4
                                 (NS + (nx - S)) b5) ->
         rw_cells psegs m' dst (zs_cells z0 NS za zf opq z1) ->
         (W <> 0 -> rw_cells psegs m' W [CB (Z.to_nat (2^wbits))
                                           (firstn (Z.to_nat whave) wb ++ skipn (Z.to_nat whave) wbody)]) ->
         evt psegs Q (MS (mkR ra' sp gp tp t0' t1' t2' (Z_to_bv 64 NS) (Z_to_bv 64 S) (Z_to_bv 64 dst) (Z_to_bv 64 0)
                    a2' a3' a4' a5' a6' a7'
                    (Z_to_bv 64 dst) (Z_to_bv 64 W) (Z_to_bv 64 8192) s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
               F (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0x118))) fc None m' (seg_rom psegs))) ->
      evt psegs Q
        (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) (Z_to_bv 64 S) a0 a1 a2 a3 a4 a5 a6 a7
                 (Z_to_bv 64 dst) (Z_to_bv 64 W) (Z_to_bv 64 src) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0x140))) fc None m (seg_rom psegs)).
  Proof.
    (*        (3): NT *)
    intros until wbody. intros SR0 SRH D0 DH D8 S0 SH N0 NH N8 WB NX LC DC NT WIFF W0 WN0 WINP DJ1 DJ2 DJ3 DJ4 DJ5 DJW
      ZS IS DST NSB WCELLS MI K.
    pose proof (munch_refl (WALL dst NS W wbits) m) as MUA. pose proof (wmono_refl psegs m) as WMA.
    (* the big cells out of the stepper's sight *)
    assert (ISh : hide (rw_cells psegs m S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5))) by exact IS. clear IS.
    assert (NSBh : hide (rw_cells psegs m NS [CB (Z.to_nat 7176) body])) by exact NSB. clear NSB.
    assert (WCh : hide (W <> 0 -> rw_cells psegs m win [CB (Z.to_nat (2^wbits)) wb] /\ rw_cells psegs m W [CB (Z.to_nat (2^wbits)) wbody]))
      by exact WCELLS. clear WCELLS.
    (* and a0,s2,7 ; bnez (align) ; li a2,112 ; mv a0,s2 ; mv a1,s4 ; jal memcpy : memcpy(dst, src, 112) *)
    zstep. zstep. first [br_f_by BA0 ltac:(apply BA0; apply land7_mod8; plia); try clear BA0 | idtac].   (*                 plia *)
    zstep. zstep. zstep. zstep.
    eapply memcpy_Z with (D := dst) (Sr := src) (n := 112) (src := cells_bytes (zs_cells z0 S za zf opq z1)) (junk := dj);
      [lia| lia| lia| lia| lia| exact (rw_cells_bytes_at _ _ _ _ ZS)
      | rewrite cells_bytes_length by (eapply rw_cells_wf; exact ZS); reflexivity| exact DST| lia| exact MI|].
    intros t0a t1a t2a a1a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a m1 MU1 WM1 MI1 DST1 SRC1.
    clear DST SRC1 MI.
    replace (ret_pc (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0x158)))) with (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0x158)))
      by (symmetry; apply ret_pc_even; [lia| reflexivity]).
    pose proof (munch_trans _ _ _ _ MUA (munch_weaken _ _ _ _ (sub_fp_in (WALL dst NS W wbits) dst (dst + 112) ltac:(left; reflexivity)) MU1)) as MUA1.
    pose proof (wmono_trans psegs _ _ _ WMA WM1) as WMA1. clear MUA WMA.
    assert (IS1 : rw_cells psegs m1 S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5))
      by (eapply rw_cells_transport_n; [apply is_cells_size| exact ISh| exact MU1| exact WM1| cbn; lia]). clear ISh.
    (*                           speed (proof only): the size by cb_size, not cbn over the unary 7176; lia over DJ3 only *)
    assert (NSB1 : rw_cells psegs m1 NS [CB (Z.to_nat 7176) body])
      by (eapply rw_cells_transport_n with (n := 7176);
            [apply cb_size; clear; lia| exact NSBh| exact MU1| exact WM1
            | cbn [disjoint_from]; first [solve [clear - DJ3; lia] | lia]]). clear NSBh.
    assert (WC1 : hide (W <> 0 -> rw_cells psegs m1 win [CB (Z.to_nat (2^wbits)) wb] /\ rw_cells psegs m1 W [CB (Z.to_nat (2^wbits)) wbody])).
    { unfold hide in WCh |- *. intros WNZ. destruct (WCh WNZ) as [C1 C2]. destruct (WINP WNZ) as (WB15 & WH & WNH & WHL).
      destruct (DJW WNZ) as (E1 & E2 & E3 & E4 & E5 & E6).
      (*                speed (proof only): the two transports' lia see only the window facts they use (the context's
         eleven disjunctions made each lia slow); the old sentence is the fallback *)
      assert (PW0 : 0 < 2^wbits) by (apply Z.pow_pos_nonneg; [first [exact Z.lt_0_2 | vm_compute; reflexivity] | exact (proj1 WB15)]).
      first
        [ solve [ clear - C1 C2 MU1 WM1 E1 E2 PW0;
                  split; [eapply rw_cells_transport_n; [apply cb_size; lia| exact C1| exact MU1| exact WM1| cbn [disjoint_from]; lia]|
                          eapply rw_cells_transport_n; [apply cb_size; lia| exact C2| exact MU1| exact WM1| cbn [disjoint_from]; lia]] ]
        | solve [ clear - C1 C2 MU1 WM1 E1 E2 E3 E4 E5 E6 PW0;
                  split; [eapply rw_cells_transport_n; [apply cb_size; lia| exact C1| exact MU1| exact WM1| cbn [disjoint_from]; lia]|
                          eapply rw_cells_transport_n; [apply cb_size; lia| exact C2| exact MU1| exact WM1| cbn [disjoint_from]; lia]] ]
        | split; [eapply rw_cells_transport_n; [apply cb_size; lia| exact C1| exact MU1| exact WM1| cbn [disjoint_from]; lia]|
                  eapply rw_cells_transport_n; [apply cb_size; lia| exact C2| exact MU1| exact WM1| cbn [disjoint_from]; lia]] ]. }
    clear WCh.
    (* and a0,s0,7 ; bnez (align) ; lui s4 ; addw a2 = 7176 ; mv a0,s0 ; mv a1,s1 ; jal memcpy : memcpy(NS, S, 7176) *)
    zstep. zstep. first [br_f_by BA1 ltac:(apply BA1; apply land7_mod8; plia); try clear BA1 | idtac].   (*                 plia *)
    zstep. zstep. zstep. zstep. zstep.
    eapply memcpy_Z with (D := NS) (Sr := S) (n := 7176)
                         (src := cells_bytes (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5))
                         (junk := body);
      [lia| lia| lia| lia| lia| exact (rw_cells_bytes_at _ _ _ _ IS1)
      | rewrite cells_bytes_length by (eapply rw_cells_wf; exact IS1); reflexivity| exact NSB1| lia| exact MI1|].
    intros t0b t1b t2b a1b a2b a3b a4b a5b a6b a7b t3b t4b t5b t6b m2 MU2 WM2 MI2 NSC SRC2.
    clear NSB1 SRC2 MI1.
    replace (ret_pc (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0x174)))) with (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0x174)))
      by (symmetry; apply ret_pc_even; [lia| reflexivity]).
    pose proof (munch_trans _ _ _ _ MUA1 (munch_weaken _ _ _ _ (sub_fp_in (WALL dst NS W wbits) NS (NS + 7176) ltac:(right; left; reflexivity)) MU2)) as MUA2.
    pose proof (wmono_trans psegs _ _ _ WMA1 WM2) as WMA2. clear MUA1 WMA1.
    assert (IS2 : rw_cells psegs m2 S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5))
      by (eapply rw_cells_transport_n; [apply is_cells_size| exact IS1| exact MU2| exact WM2| cbn; lia]). clear IS1.
    assert (WC2 : hide (W <> 0 -> rw_cells psegs m2 win [CB (Z.to_nat (2^wbits)) wb] /\ rw_cells psegs m2 W [CB (Z.to_nat (2^wbits)) wbody])).
    { unfold hide in WC1 |- *. intros WNZ. destruct (WC1 WNZ) as [C1 C2]. destruct (WINP WNZ) as (WB15 & WH & WNH & WHL).
      destruct (DJW WNZ) as (E1 & E2 & E3 & E4 & E5 & E6).
      (*                speed (proof only), as WC1: NS's footprint needs E3 / E4 *)
      assert (PW0 : 0 < 2^wbits) by (apply Z.pow_pos_nonneg; [first [exact Z.lt_0_2 | vm_compute; reflexivity] | exact (proj1 WB15)]).
      first
        [ solve [ clear - C1 C2 MU2 WM2 E3 E4 PW0;
                  split; [eapply rw_cells_transport_n; [apply cb_size; lia| exact C1| exact MU2| exact WM2| cbn [disjoint_from]; lia]|
                          eapply rw_cells_transport_n; [apply cb_size; lia| exact C2| exact MU2| exact WM2| cbn [disjoint_from]; lia]] ]
        | solve [ clear - C1 C2 MU2 WM2 E1 E2 E3 E4 E5 E6 PW0;
                  split; [eapply rw_cells_transport_n; [apply cb_size; lia| exact C1| exact MU2| exact WM2| cbn [disjoint_from]; lia]|
                          eapply rw_cells_transport_n; [apply cb_size; lia| exact C2| exact MU2| exact WM2| cbn [disjoint_from]; lia]] ]
        | split; [eapply rw_cells_transport_n; [apply cb_size; lia| exact C1| exact MU2| exact WM2| cbn [disjoint_from]; lia]|
                  eapply rw_cells_transport_n; [apply cb_size; lia| exact C2| exact MU2| exact WM2| cbn [disjoint_from]; lia]] ]. }
    clear WC1.
    (* dest's 112 bytes, field by field; the copy's 7176 bytes, field by field (its last run hidden) *)
    assert (DST2 : rw_cells psegs m2 dst (zs_cells z0 S za zf opq z1)).
    { eapply rw_cells_transport_n; [apply zs_cells_size| | exact MU2| exact WM2| cbn; lia].
      eapply recast_CB; [exact DST1| eapply rw_cells_wf; exact ZS| reflexivity| reflexivity]. }
    clear DST1.
    assert (NS2 : rw_cells psegs m2 NS (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5))
      by (eapply recast_CB; [exact NSC| eapply rw_cells_wf; exact IS2| reflexivity| reflexivity]).
    clear NSC.
    (* the fields the rest reads or writes; the copy's last run (codes[] ..) is never touched again *)
    apply is_cells_split in IS2.
    destruct IS2 as (I_STRM & I_MODE & I_B1 & I_WB & I_B2 & I_WH & I_B2' & I_WIN & I_B3 & I_LC & I_DC & I_B4 & I_NX & I_B5).
    clear I_STRM I_MODE I_B1 I_B2 I_B2' I_B3 I_B4 I_B5.
    apply is_cells_split in NS2.
    destruct NS2 as (N_STRM & N_MODE & N_B1 & N_WB & N_B2 & N_WH & N_B2' & N_WIN & N_B3 & N_LC & N_DC & N_B4 & N_NX & N_B5).
    assert (N_B5h : hide (rw_cells psegs m2 (NS + 168) [CB 7008 b5])) by exact N_B5. clear N_B5.
    apply zs_cells_split in DST2. destruct DST2 as (D_Z0 & D_ST & D_ZA & D_ZF & D_OP & D_Z1).
    clear ZS.
    assert (DJ1h : hide (dst + 112 <= src \/ src + 112 <= dst)) by exact DJ1. clear DJ1.
    (* the finer write set from here on: the copy's head (its fields), dest, the window *)
    pose proof (munch_refl [(NS, NS + 168); (dst, dst + 112); (W, W + wlen W wbits)] m2) as MUF.
    pose proof (munch_refl [(NS, NS + 168)] m2) as MUH.
    pose proof (wmono_refl psegs m2) as WMF. unfold WALL in MUA2.
    (* mv a0,s2 ; ld a3 = S->lencode ; sd s2 -> copy->strm ; add a2 = S + 1384 ; add a1 = NS + 1384 *)
    zstep. zstep. zstep. zstep. zstep.
    (*        (4): THE ISSUED CODE: lencode := rebase S NS lencode and distcode := rebase_issued_dist S NS lencode
       distcode, under lencode's ONE range test (+ 0x188 .. + 0x1f8): ZiCopyWalkULem.lendist_step (the patched text:
       lencode_step, then distcode_step with its own test) *)
    eapply lendist_step with (dc := dc);
      [lia| lia| lia| lia| lia| lia| lia| exact NT| exact I_DC| exact N_LC| exact N_DC| exact MI2|].
    intros a3d a4d a5d a6d a7d m4 MU4 WM4 MI4 NLC4 NDC4. clear N_LC N_DC MI2.
    assert (MUA4 : munch [(dst, dst + 112); (NS, NS + 7176); (W, W + wlen W wbits)] m m4)
      by (eapply munch_trans; [exact MUA2| eapply munch_weaken; [| exact MU4]; subfp]).
    assert (MUF4 : munch [(NS, NS + 168); (dst, dst + 112); (W, W + wlen W wbits)] m2 m4)
      by (eapply munch_trans; [exact MUF| eapply munch_weaken; [| exact MU4]; subfp]).
    pose proof (wmono_trans psegs _ _ _ WMA2 WM4) as WMA4. pose proof (wmono_trans psegs _ _ _ WMF WM4) as WMF4.
    assert (MUH4 : munch [(NS, NS + 168)] m2 m4)
      by (eapply munch_trans; [exact MUH| eapply munch_weaken; [| exact MU4]; subfp]).
    clear MUA2 MUF MUH WMA2 WMF.
    match type of MU4 with munch _ ?m0x _ => xport_all m0x m4 MU4 WM4 end. clear MU4 WM4.
    (* next := NS + (next - S): ld ; sub ; srl ; li ; bltu (trap) ; not ; bltu (trap) ; add ; sd *)
    zstep. zstep. zstep. zstep. zstep.
    rewrite Z.shiftr_div_pow2 by plia.
    br_f_by BN1 ltac:(first [solve [clear_disj; ZBridge.mlia] | ZBridge.mlia]). try clear BN1.   (*                speed *)
    zstep. rewrite (ZBridge.zb_lxor_ones (NS + 1384)) by plia. zstep.
    first [br_f_by BN2 ltac:(plia); try clear BN2 | bf BN2].   (*                speed: bf BN2 = br_f_by BN2 lia, pruned *)
    zstep. zstep.
    replace (NS + 1384 + (nx + - (S + 1384))) with (NS + (nx - S)) in N_NX by lia.
    (* beqz s3: the window copy, when there is a window *)
    destruct (Z.eq_dec W 0) as [WZ|WNZ].
    - (* no window: beqz taken ; li a1,0 ; sd s3 -> copy->window ; j ; sd s0 -> dest->state ; j the epilogue *)
      subst W. clear MUH4. zstep. bt BW.
      zstep. zstep. zstep. zstep. zstep.
      (*        (5): the stepper's own name for the memory here depends on the names in use (the patched walk had
         one memory more): it is named m5, as the moved text expects *)
      match goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m5 end.
      (*                speed (proof only): the size 7008 by vm_compute (not cbn over the unary nat); lia over DJ3, N0 *)
      assert (N_B5 : rw_cells psegs m5 (NS + 168) [CB 7008 b5])
        by (eapply rw_cells_transport_n with (n := 7008);
              [vm_compute; reflexivity| exact N_B5h| exact MUF4| exact WMF4
              | cbn [disjoint_from]; unfold wlen; cbn; first [solve [clear - DJ3 N0; lia] | lia]]).
      eapply K.
      + unfold WALL. exact MUA4.
      + exact WMA4.
      + exact MI4.
      + apply is_cells_split. repeat match goal with |- _ /\ _ => split end; assumption.
      + apply zs_cells_split. repeat match goal with |- _ /\ _ => split end; assumption.
      + intros H; exfalso; apply H; reflexivity.
    - (* a window: lwu a2 = whave ; ld a1 = S->window ; mv a0,s3 ; jal memcpy : memcpy(W, win, whave) *)
      destruct (WINP WNZ) as (WB15 & WH & WNH & WHL0 & WHL).
      assert (WHV : 0 <= whave < 2^32)
        by (pose proof (Z.pow_le_mono_r 2 wbits 23 ltac:(lia) ltac:(lia)) as PWM; change (2^23) with 8388608 in PWM; lia).
      assert (EH : hide ((dst + 112 <= win \/ win + 2^wbits <= dst) /\ (dst + 112 <= W \/ W + 2^wbits <= dst)
                 /\ (NS + 7176 <= win \/ win + 2^wbits <= NS) /\ (NS + 7176 <= W \/ W + 2^wbits <= NS)
                 /\ (W + 2^wbits <= S \/ S + 7176 <= W) /\ (W + 2^wbits <= win \/ win + 2^wbits <= W))) by exact (DJW WNZ).
      clear DJW WINP.
      assert (DJh : hide ((dst + 112 <= S \/ S + 7176 <= dst) /\ (NS + 7176 <= src \/ src + 112 <= NS) /\ (NS + 7176 <= S \/ S + 7176 <= NS)))
        by (unfold hide; first [exact (conj DJ2 (conj DJ4 DJ5)) | tauto]).   (*                speed: the term, not tauto *)
      clear DJ2 DJ4 DJ5 I_LC I_DC I_NX.
      zstep. bf BW.
      zstep. rewrite (zx32_small whave) by lia.
      zstep. zstep. zstep.
      (*        (5), the same line for the window path *)
      match goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m5 end.
      clear I_WB I_WIN I_WH.
      assert (PW1 : 0 < 2^wbits) by (apply Z.pow_pos_nonneg; lia).
      assert (PW2 : 2^wbits <= 2^23) by (apply Z.pow_le_mono_r; lia).
      assert (WL : wlen W wbits = 2^wbits) by (unfold wlen; rewrite (proj2 (Z.eqb_neq W 0) WNZ); reflexivity).
      rewrite WL in MUA4, MUF4.
      assert (WC5 : rw_cells psegs m5 win [CB (Z.to_nat (2^wbits)) wb] /\ rw_cells psegs m5 W [CB (Z.to_nat (2^wbits)) wbody]).
      { unfold hide in WC2, EH. destruct (WC2 WNZ) as [C1 C2]. destruct EH as (E1 & E2 & E3 & E4 & E5 & E6).
        split.
        - eapply rw_cells_transport_n; [apply cb_size; lia| exact C1| exact MUH4| exact WMF4| cbn [disjoint_from]; lia].
        - eapply rw_cells_transport_n; [apply cb_size; lia| exact C2| exact MUH4| exact WMF4| cbn [disjoint_from]; lia]. }
      clear WC2. destruct WC5 as [C1 C2].
      assert (E6 : W + 2^wbits <= win \/ win + 2^wbits <= W)
        by (unfold hide in EH; first [exact (proj2 (proj2 (proj2 (proj2 (proj2 EH))))) | tauto]).   (*                speed *)
      (* the grant's first whave bytes take the source window's; the rest stays *)
      assert (BLw : length wbody = Z.to_nat (2^wbits)) by (pose proof (rw_cells_wf _ _ _ C2) as WF; cbn in WF; tauto).
      assert (BLs : length wb = Z.to_nat (2^wbits)) by (pose proof (rw_cells_wf _ _ _ C1) as WF; cbn in WF; tauto).
      rewrite <- BLw in C2.
      destruct (H_uwrunU.cb_split3 m5 W wbody 0 (Z.to_nat whave) C2 ltac:(lia)) as (WA & WMID & WCC).
      cbn [skipn firstn Nat.add] in WMID, WCC. rewrite Z.add_0_r in WMID, WCC. rewrite Z2Nat.id in WCC by lia.
      assert (SRCB : bytes_at psegs m5 win (firstn (Z.to_nat whave) wb)).
      { pose proof (rw_cells_bytes_at _ _ _ _ C1) as BW0. cbn [cells_bytes cbytes] in BW0. rewrite app_nil_r in BW0.
        rewrite <- (firstn_skipn (Z.to_nat whave) wb) in BW0. apply bytes_at_app in BW0. exact (proj1 BW0). }
      eapply (H_uwrunU.memcpy_Z0 Q m5 F fc) with (D := W) (Sr := win) (n := whave) (src := firstn (Z.to_nat whave) wb)
                                               (junk := firstn (Z.to_nat whave) wbody);
        [lia| lia| lia| lia| lia| exact SRCB| rewrite length_firstn; lia| exact WMID| lia| exact MI4|].
      intros t0c t1c t2c a1c a2c a3c' a4c' a5c' a6c a7c t3c t4c t5c t6c m6 MU6 WM6 MI6 WC6 SRC6.
      clear C1 SRC6 MI4 SRCB WMID.
      replace (ret_pc (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0x230)))) with (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0x230)))
        by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      assert (WCC6 : rw_cells psegs m6 (W + whave) [CB (length wbody - 0 - Z.to_nat whave) (skipn (Z.to_nat whave) wbody)])
        by (eapply rw_cells_transport; [exact WCC| exact MU6| exact WM6| cbn; lia]).
      assert (WN6 : rw_cells psegs m6 W [CB (Z.to_nat (2^wbits)) (firstn (Z.to_nat whave) wb ++ skipn (Z.to_nat whave) wbody)]).
      { assert (LF : length (firstn (Z.to_nat whave) wb) = Z.to_nat whave) by (rewrite length_firstn; lia).
        replace (Z.to_nat (2^wbits))
          with (length (@nil byte ++ firstn (Z.to_nat whave) wb ++ skipn (Z.to_nat whave) wbody))
          by (rewrite !length_app, length_skipn, LF; cbn [length]; lia).
        apply (H_uwrunU.cb_merge3 m6 W [] (firstn (Z.to_nat whave) wb) (skipn (Z.to_nat whave) wbody)).
        - cbn [length]. apply H_uwrunU.rw_cells_CB0'. lia.
        - cbn [length]. rewrite LF. change (Z.of_nat 0) with 0. rewrite Z.add_0_r. exact WC6.
        - cbn [length]. rewrite LF, length_skipn. change (Z.of_nat 0) with 0. rewrite Z.add_0_r, Z2Nat.id by lia.
          replace (length wbody - Z.to_nat whave)%nat with (length wbody - 0 - Z.to_nat whave)%nat by lia. exact WCC6. }
      clear WC6 WCC6 WCC WA C2 E6.
      assert (WC6h : hide (rw_cells psegs m6 W [CB (Z.to_nat (2^wbits))
                                                 (firstn (Z.to_nat whave) wb ++ skipn (Z.to_nat whave) wbody)])) by exact WN6.
      clear WN6.
      unfold hide in EH. destruct EH as (_ & E2 & _ & E4 & _ & _).
      assert (MUA6 : munch [(dst, dst + 112); (NS, NS + 7176); (W, W + 2^wbits)] m m6)
        by (eapply munch_trans; [exact MUA4| eapply munch_weaken; [| exact MU6]; subfp]).
      assert (MUF6 : munch [(NS, NS + 168); (dst, dst + 112); (W, W + 2^wbits)] m2 m6)
        by (eapply munch_trans; [exact MUF4| eapply munch_weaken; [| exact MU6]; subfp]).
      pose proof (wmono_trans psegs _ _ _ WMA4 WM6) as WMA6. pose proof (wmono_trans psegs _ _ _ WMF4 WM6) as WMF6.
      clear MUA4 MUF4 MUH4 WMA4 WMF4.
      match type of MU6 with munch _ ?m0x _ => xport_all m0x m6 MU6 WM6 end. clear MU6 WM6.
      pose proof (munch_refl [(NS, NS + 168); (dst, dst + 112)] m6) as MUW. pose proof (wmono_refl psegs m6) as WMW.
      (* mv a0,s2 ; li a1,0 ; sd s3 -> copy->window ; j ; sd s0 -> dest->state ; j the epilogue *)
      zstep. zstep. zstep. zstep. zstep. zstep.
      match goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        assert (N_B5 : rw_cells psegs mm (NS + 168) [CB 7008 b5])
          by (eapply (rw_cells_transport_n _ _ _ _ _ 7008); [reflexivity| exact N_B5h| exact MUF6| exact WMF6| cbn [disjoint_from]; lia]);
        assert (WCE : rw_cells psegs mm W [CB (Z.to_nat (2^wbits)) (firstn (Z.to_nat whave) wb ++ skipn (Z.to_nat whave) wbody)])
          by (eapply rw_cells_transport_n; [apply cb_size; lia| exact WC6h| exact MUW| exact WMW| cbn [disjoint_from]; lia])
      end.
      eapply K.
      + unfold WALL. rewrite WL. exact MUA6.
      + exact WMA6.
      + exact MI6.
      + apply is_cells_split. repeat match goal with |- _ /\ _ => split end; assumption.
      + apply zs_cells_split. repeat match goal with |- _ /\ _ => split end; assumption.
      + intros _. exact WCE.
  Qed.
End L23.
