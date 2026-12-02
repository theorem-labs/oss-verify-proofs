(*        (seat of             , on loan to             )             A LABELLED TRIAL EDITION: NOT THE ROW OWNER's
   EDITION (the Orig row is           's), UNREAD. FOR THE ORIGINAL (issued zlib 1.4, no patch 02) inflateCopy AT THE
   PLAIN BUILD: the tail of its walk. THESE ARE THE NO-PATCH IMAGE's ADDRESSES; the delivered image (issued + 17) will
   move them, by the moving tool. Every address below is read against the listing
                                                 (md5         , inflateCopy =        , its l.15095-15211).
   Made from the patched tree's DP/Zi/ZiCopyTailP.v 439c665b (mmap-port's text, whose own header follows). WHAT
   DIFFERS, each place marked `      `:
   (R) the Require lines, by the moved texts' convention (DP -> Orig.DP, DslSpec.LibRepP -> Orig.DslSpec.LibRepP);
   (1) NEW: issued_dist_in, issued_dist_out (the issued law of distcode by lencode's side; the plain twins of
             's two at UBSan);
   (2) lc_stepP and dc_stepP are GONE; in their place ONE lemma ld_stepP, + 0x168 .. + 0x198: the issued code has
       ONE range test, lencode's, and BOTH stores under it (the source's distcode read from S + 128);
   (3) copy_tailP: entry + 0x138 (the patched: + 0x130), exit + 0xf4 (+ 0xfc); at the exit a0 = dst and a2 = 0 (the
       patched: a0 = 0, a2 = dst: the original keeps dest in a0 and the return code in a2); the copy's distcode in
       the post is ZiCopyP.rebase_issued_dist S NS lc dc (the patched: rebase S NS dc); the three memcpy return
       points are + 0x144, + 0x158, + 0x1c0; NO new premise (the plain build has no check that could trap);
   (4) the walk lines between the calls, by the original's instructions (each commented);
   (5) the window path names its memory (mW) instead of relying on the stepper's own name.
   Every other line is the patched text. *)
(* mmap-port (ZI_COPY_P,           ): the plain set-16 inflateCopy's tail, + 0x104 (the first memcpy) to the epilogue
   (+ 0x4c), on the Z_OK paths: memcpy(dest, source, 112), memcpy(copy, state, 7176), the copy's strm, patch 02's rebase
   of lencode / distcode, next, the window memcpy, the copy's window field and dest's state field. The plain twin of
   pc-inflate's DU/Zi/ZiCopyWalkULem copy_tail (same statement shape; the plain code's registers and offsets). NEW.
   r2 (10-30       , gap G2): a window's wbits may be up to 23 (srep_inf's isk_inv), not only 15. REPLACE. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateApi2.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
(*        (R): the original program's image, address table, preservation kit, library representation and Zi texts *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.   (* image-free tactics, as the plain arms use *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ZHooksD DslMonad DslPrimD DslZlibD LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (*      LibRepP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import HookRawP ZiCopyP ZiCopyWalkP ZiCopyWalkPLem. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import HookP.   (*      HookP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require H_uwrunP.   (* zlib 1.4: memcpy_Z0P, cb_split3P, cb_merge3P for the whave bytes *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.   (* rw_cells_app *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
(*                          speed (         step 1, proof-only): lia without zify_cheap_cleanup, as the 11-15 plain arms *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** ZiCopyWalkPLem's three shift facts, for wbits up to 23 (r2) *)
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

(*        (1): the issued law of distcode (ZiCopyP.rebase_issued_dist), by lencode's side of the source's codes[] *)
Lemma issued_dist_in : forall S NB lp dp, in_codes S lp ->
  rebase_issued_dist S NB lp dp = NB + IS_CODES + (dp - codes_lo S).
Proof.
  intros S NB lp dp [H1 H2]. unfold rebase_issued_dist.
  rewrite (proj2 (Z.leb_le _ _) H1), (proj2 (Z.leb_le _ _) H2). reflexivity.
Qed.

Lemma issued_dist_out : forall S NB lp dp, ~ in_codes S lp -> rebase_issued_dist S NB lp dp = dp.
Proof.
  intros S NB lp dp H. unfold rebase_issued_dist, in_codes in *.
  destruct (Z.leb_spec (codes_lo S) lp); destruct (Z.leb_spec lp (codes_last S)); cbn; try reflexivity. lia.
Qed.

Section T.
  Context {rc : runConstT}.

  (** zlib 1.4, THE ORIGINAL plain inflateCopy (                 , read off the listing): on the Z_OK paths s0 = NS (the
      copy), s1 = S (the source state), s2 = W (the new window or 0), s3 = src, s4 = dst, s5 = 8192; dest stays in a0
      and the return code in a2; lencode / distcode / next sit at 120 / 128 / 160, codes[] at 1384. *)

  (*        (2): THE ISSUED rebase of lencode AND distcode, + 0x168 (inflateCopy+0x118) .. + 0x198 (inflateCopy+0x148): ONE range test,
     lencode's: [bltu lc, S + 1384] (+ 0x168) ; [addw a3,s5,-1036 ; add a3,s1,a3 ; bltu S + 7156, lc] (+ 0x16c .. + 0x174);
     else `add a3,s0,1384 ; ld a4,128(s1) ; sub a2,a2,a1 ; add a2,a3,a2 ; sub a3,a3,a1 ; add a3,a3,a4 ; sd a2,120(s0) ;
     sd a3,128(s0)`: lencode := NS + 1384 + (lencode - (S + 1384)) and distcode := NS + 1384 - (S + 1384) + distcode,
     the source's distcode read from S + 128, WITHOUT a test of its own. Registers at entry: s0 = NS, s1 = S, a1 = S +
     1384, a2 = lencode, s5 = 8192; scratch a2, a3, a4. In the place of the patched text's lc_stepP and dc_stepP. *)
  Lemma ld_stepP : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 a0 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (S NS lc dc : Z),
    0 < S -> S + 7176 <= 2^47 -> 0 < NS -> NS + 7176 <= 2^47 -> 0 <= lc < 2^64 -> 0 <= dc < 2^64 ->
    (NS + 7176 <= S \/ S + 7176 <= NS) ->
    rw_cells psegs m (S + 128) [C8 (Z_to_bv 64 dc)] ->
    rw_cells psegs m (NS + 120) [C8 (Z_to_bv 64 lc)] -> rw_cells psegs m (NS + 128) [C8 (Z_to_bv 64 dc)] ->
    mem_inv psegs m ->
    (forall (a2' a3' a4' : word) (m' : mem), munch [(NS + 120, NS + 136)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (NS + 120) [C8 (Z_to_bv 64 (rebase S NS lc))] ->
       rw_cells psegs m' (NS + 128) [C8 (Z_to_bv 64 (rebase_issued_dist S NS lc dc))] ->
       evt psegs Q (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) (Z_to_bv 64 S) a0 (Z_to_bv 64 (S + 1384)) a2' a3' a4'
                  a5 a6 a7 s2 s3 s4 (Z_to_bv 64 8192) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0x198))) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) (Z_to_bv 64 S) a0 (Z_to_bv 64 (S + 1384)) (Z_to_bv 64 lc) a3 a4
               a5 a6 a7 s2 s3 s4 (Z_to_bv 64 8192) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0x168))) fc None m (seg_rom psegs)).
  Proof.
    intros until dc. intros S0 SH N0 NH LC0 DC0 DJ SD CL CD MI K.
    pose proof (munch_refl [(NS + 120, NS + 136)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* bltu a2,a1,+ 0x198 *)
    zstep.
    destruct (Z_lt_le_dec lc (S + 1384)) as [L1|L1].
    - bt BB1.
      assert (NI : ~ in_codes S lc)
        by (unfold in_codes, codes_lo, codes_last, IS_CODES, CODE_SIZE, ENOUGH, ENOUGH_LENS, ENOUGH_DISTS; cbn; lia).
      eapply K; [exact MU| exact WM| exact MI| |].
      + rewrite (rebase_out S NS lc) by exact NI. exact CL.
      + rewrite (issued_dist_out S NS lc dc) by exact NI. exact CD.
    - bf BB1.
      (* addw a3,s5,-1036 ; add a3,s1,a3 ; bltu a3,a2,+ 0x198 *)
      zstep. zstep. zstep.
      destruct (Z_lt_le_dec (S + 7156) lc) as [L2|L2].
      + bt BB2.
        assert (NI : ~ in_codes S lc)
          by (unfold in_codes, codes_lo, codes_last, IS_CODES, CODE_SIZE, ENOUGH, ENOUGH_LENS, ENOUGH_DISTS; cbn; lia).
        eapply K; [exact MU| exact WM| exact MI| |].
        * rewrite (rebase_out S NS lc) by exact NI. exact CL.
        * rewrite (issued_dist_out S NS lc dc) by exact NI. exact CD.
      + bf BB2.
        assert (IC : in_codes S lc)
          by (unfold in_codes, codes_lo, codes_last, IS_CODES, CODE_SIZE, ENOUGH, ENOUGH_LENS, ENOUGH_DISTS; cbn; lia).
        (* add a3,s0,1384 ; ld a4,128(s1) ; sub a2,a2,a1 ; add a2,a3,a2 ; sub a3,a3,a1 ; add a3,a3,a4 ;
           sd a2,120(s0) ; sd a3,128(s0) *)
        zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        eapply K; [exact MU| exact WM| exact MI| |].
        * rewrite (rebase_in S NS lc) by exact IC. unfold codes_lo, IS_CODES.
          match type of CL with rw_cells _ _ _ [C8 (Z_to_bv 64 ?v)] =>
            replace v with (NS + 1384 + (lc - (S + 1384))) in CL by lia end.
          exact CL.
        * rewrite (issued_dist_in S NS lc dc) by exact IC. unfold codes_lo, IS_CODES.
          match type of CD with rw_cells _ _ _ [C8 (Z_to_bv 64 ?v)] =>
            replace v with (NS + 1384 + (dc - (S + 1384))) in CD by lia end.
          exact CD.
  Qed.

  (** the walk's write set: dest, the new state, the new window (empty when there is none) *)
  Definition wlen (W wbits : Z) : Z := if W =? 0 then 0 else 2^wbits.
  Definition WALL (dst NS W wbits : Z) : list (Z * Z) := [(dst, dst + 112); (NS, NS + 7176); (W, W + wlen W wbits)].

  (**        (3): THE ORIGINAL inflateCopy from + 0x138 (inflateCopy+0xe8, `li a2,112` before the first memcpy, where the window
      and the no-window paths meet) to + 0xf4 (inflateCopy+0xa4, the epilogue's first load) on the Z_OK paths: the three
      memcpys, the copy's strm / lencode / distcode / next / window fields, dest's state field (+ 0xf0 `sd s0,56(a0)`).
      Entry registers: s0 = NS (the copy), s1 = S, s2 = W (the new window or 0), s3 = a1 = src, s4 = dst. At the exit
      a0 = dst and a2 = 0 (Z_OK, moved to a0 by the epilogue's `mv a0,a2` at + 0x114). The copy's distcode is the
      ISSUED law's: rebase_issued_dist S NS lc dc. zlib 1.4: the window memcpy copies whave bytes: the new window holds
      the source's first whave bytes, then its own; whave is read only with a window *)
  Lemma copy_tailP : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (src dst S NS W win wbits whave mode lc dc nx za zf opq : Z)
      (z0 z1 dj b1 b2 b2' b3 b4 b5 body wb wbody : list byte),
      0 < src -> src + 112 <= 2^47 -> 0 < dst -> dst + 112 <= 2^47 -> dst mod 8 = 0 ->
      0 < S -> S + 7176 <= 2^47 -> 0 < NS -> NS + 7176 <= 2^47 -> NS mod 8 = 0 ->
      0 <= wbits < 2^32 -> S + 1384 <= nx <= S + 1384 + 5776 -> 0 <= lc < 2^64 -> 0 <= dc < 2^64 ->
      (W = 0 <-> win = 0) -> 0 <= W -> 0 <= win ->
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
      (forall (ra' t0' t1' t2' a1' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
         munch (WALL dst NS W wbits) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
         (*        (3): the copy's distcode by the issued law *)
         rw_cells psegs m' NS (is_cells dst mode b1 wbits b2 whave b2' W b3 (rebase S NS lc) (rebase_issued_dist S NS lc dc) b4
                                 (NS + (nx - S)) b5) ->
         rw_cells psegs m' dst (zs_cells z0 NS za zf opq z1) ->
         (W <> 0 -> rw_cells psegs m' W [CB (Z.to_nat (2^wbits))
                                           (firstn (Z.to_nat whave) wb ++ skipn (Z.to_nat whave) wbody)]) ->
         (*        (3): a0 = dst, a2 = 0 ; + 0xf4 *)
         evt psegs Q (MS (mkR ra' sp gp tp t0' t1' t2' (Z_to_bv 64 NS) (Z_to_bv 64 S) (Z_to_bv 64 dst) a1' (Z_to_bv 64 0)
                    a3' a4' a5' a6' a7'
                    (Z_to_bv 64 W) (Z_to_bv 64 src) (Z_to_bv 64 dst) (Z_to_bv 64 8192) s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
               F (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0xf4))) fc None m' (seg_rom psegs))) ->
      evt psegs Q
        (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) (Z_to_bv 64 S) a0 (Z_to_bv 64 src) a2 a3 a4 a5 a6 a7
                 (Z_to_bv 64 W) (Z_to_bv 64 src) (Z_to_bv 64 dst) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0x138))) fc None m (seg_rom psegs)).
  Proof.
    intros until wbody. intros SR0 SRH D0 DH D8 S0 SH N0 NH N8 WB NX LC DC WIFF W0 WN0 WINP DJ1 DJ2 DJ3 DJ4 DJ5 DJW
      ZS IS DST NSB WCELLS MI K.
    pose proof (munch_refl (WALL dst NS W wbits) m) as MUA. pose proof (wmono_refl psegs m) as WMA.
    (* the big cells out of the stepper's sight *)
    assert (ISh : hide (rw_cells psegs m S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5))) by exact IS. clear IS.
    assert (NSBh : hide (rw_cells psegs m NS [CB (Z.to_nat 7176) body])) by exact NSB. clear NSB.
    assert (WCh : hide (W <> 0 -> rw_cells psegs m win [CB (Z.to_nat (2^wbits)) wb] /\ rw_cells psegs m W [CB (Z.to_nat (2^wbits)) wbody]))
      by exact WCELLS. clear WCELLS.
    (* li a2,112 ; mv a0,s4 ; jal memcpy : memcpy(dst, src, 112) *)
    zstep. zstep. zstep.
    eapply memcpy_Z with (D := dst) (Sr := src) (n := 112) (src := cells_bytes (zs_cells z0 S za zf opq z1)) (junk := dj);
      [lia| lia| lia| lia| lia| exact (rw_cells_bytes_at _ _ _ _ ZS)
      | rewrite cells_bytes_length by (eapply rw_cells_wf; exact ZS); reflexivity| exact DST| lia| exact MI|].
    intros t0a t1a t2a a1a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a m1 MU1 WM1 MI1 DST1 SRC1.
    clear DST SRC1 MI.
    (*        (3): the first memcpy returns to + 0x144 *)
    replace (ret_pc (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0x144)))) with (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0x144)))
      by (symmetry; apply ret_pc_even; [lia| reflexivity]).
    pose proof (munch_trans _ _ _ _ MUA (munch_weaken _ _ _ _ (sub_fp_in (WALL dst NS W wbits) dst (dst + 112) ltac:(left; reflexivity)) MU1)) as MUA1.
    pose proof (wmono_trans psegs _ _ _ WMA WM1) as WMA1. clear MUA WMA.
    assert (IS1 : rw_cells psegs m1 S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5))
      by (eapply rw_cells_transport_n; [apply is_cells_size| exact ISh| exact MU1| exact WM1| cbn; lia]). clear ISh.
    (*               speed: the size 7176 by cb_size, no cbn over Z.to_nat 7176 (4.6 s); lia over the dst / NS facts only *)
    assert (NSB1 : rw_cells psegs m1 NS [CB (Z.to_nat 7176) body])
      by (eapply rw_cells_transport_n; [apply cb_size; lia| exact NSBh| exact MU1| exact WM1|
            cbn [disjoint_from]; clear - DJ3 N0 NH D0 DH; lia]). clear NSBh.
    assert (WC1 : hide (W <> 0 -> rw_cells psegs m1 win [CB (Z.to_nat (2^wbits)) wb] /\ rw_cells psegs m1 W [CB (Z.to_nat (2^wbits)) wbody])).
    { unfold hide in WCh |- *. intros WNZ. destruct (WCh WNZ) as [C1 C2]. destruct (WINP WNZ) as (WB15 & WH & WNH & WHL).
      destruct (DJW WNZ) as (E1 & E2 & E3 & E4 & E5 & E6).
      (*               speed: lia over the window's bounds and disjointness only (the full context has 11 disjunctions) *)
      split; [eapply rw_cells_transport_n; [apply cb_size; clear - WHL; lia| exact C1| exact MU1| exact WM1|
                                            cbn [disjoint_from]; clear - E1 E2 E3 E4 WB15 WHL; lia]|
              eapply rw_cells_transport_n; [apply cb_size; clear - WHL; lia| exact C2| exact MU1| exact WM1|
                                            cbn [disjoint_from]; clear - E1 E2 E3 E4 WB15 WHL; lia]]. }
    clear WCh.
    (* lui s5,2 ; addw a2 = 7176 ; mv a0,s0 ; mv a1,s1 ; jal memcpy : memcpy(NS, S, 7176) *)
    zstep. zstep. zstep. zstep. zstep.
    eapply memcpy_Z with (D := NS) (Sr := S) (n := 7176)
                         (src := cells_bytes (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5))
                         (junk := body);
      [lia| lia| lia| lia| lia| exact (rw_cells_bytes_at _ _ _ _ IS1)
      | rewrite cells_bytes_length by (eapply rw_cells_wf; exact IS1); reflexivity| exact NSB1| lia| exact MI1|].
    intros t0b t1b t2b a1b a2b a3b a4b a5b a6b a7b t3b t4b t5b t6b m2 MU2 WM2 MI2 NSC SRC2.
    clear NSB1 SRC2 MI1.
    (*        (3): the second memcpy returns to + 0x158 *)
    replace (ret_pc (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0x158)))) with (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0x158)))
      by (symmetry; apply ret_pc_even; [lia| reflexivity]).
    pose proof (munch_trans _ _ _ _ MUA1 (munch_weaken _ _ _ _ (sub_fp_in (WALL dst NS W wbits) NS (NS + 7176) ltac:(right; left; reflexivity)) MU2)) as MUA2.
    pose proof (wmono_trans psegs _ _ _ WMA1 WM2) as WMA2. clear MUA1 WMA1.
    assert (IS2 : rw_cells psegs m2 S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5))
      by (eapply rw_cells_transport_n; [apply is_cells_size| exact IS1| exact MU2| exact WM2| cbn; lia]). clear IS1.
    assert (WC2 : hide (W <> 0 -> rw_cells psegs m2 win [CB (Z.to_nat (2^wbits)) wb] /\ rw_cells psegs m2 W [CB (Z.to_nat (2^wbits)) wbody])).
    { unfold hide in WC1 |- *. intros WNZ. destruct (WC1 WNZ) as [C1 C2]. destruct (WINP WNZ) as (WB15 & WH & WNH & WHL).
      destruct (DJW WNZ) as (E1 & E2 & E3 & E4 & E5 & E6).
      (*               speed: as for WC1 *)
      split; [eapply rw_cells_transport_n; [apply cb_size; clear - WHL; lia| exact C1| exact MU2| exact WM2|
                                            cbn [disjoint_from]; clear - E1 E2 E3 E4 WB15 WHL; lia]|
              eapply rw_cells_transport_n; [apply cb_size; clear - WHL; lia| exact C2| exact MU2| exact WM2|
                                            cbn [disjoint_from]; clear - E1 E2 E3 E4 WB15 WHL; lia]]. }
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
    (*        (4): mv a0,s4 ; ld a2 = S->lencode ; add a1 = S + 1384 ; sd s4 -> copy->strm *)
    zstep. zstep. zstep. zstep.
    (*        (4): THE ISSUED CODE: lencode := rebase S NS lencode and distcode := rebase_issued_dist S NS lencode
       distcode, under lencode's ONE range test (+ 0x168 .. + 0x198): ld_stepP (the patched text: lc_stepP, then
       dc_stepP with its own test) *)
    eapply ld_stepP with (dc := dc);
      [lia| lia| lia| lia| lia| lia| lia| exact I_DC| exact N_LC| exact N_DC| exact MI2|].
    intros a2d a3d a4d m4 MU4 WM4 MI4 NLC4 NDC4. clear N_LC N_DC MI2.
    assert (MUA4 : munch [(dst, dst + 112); (NS, NS + 7176); (W, W + wlen W wbits)] m m4)
      by (eapply munch_trans; [exact MUA2| eapply munch_weaken; [| exact MU4]; subfp]).
    assert (MUF4 : munch [(NS, NS + 168); (dst, dst + 112); (W, W + wlen W wbits)] m2 m4)
      by (eapply munch_trans; [exact MUF| eapply munch_weaken; [| exact MU4]; subfp]).
    pose proof (wmono_trans psegs _ _ _ WMA2 WM4) as WMA4. pose proof (wmono_trans psegs _ _ _ WMF WM4) as WMF4.
    assert (MUH4 : munch [(NS, NS + 168)] m2 m4)
      by (eapply munch_trans; [exact MUH| eapply munch_weaken; [| exact MU4]; subfp]).
    clear MUA2 MUF MUH WMA2 WMF.
    match type of MU4 with munch _ ?m0x _ => xport_all m0x m4 MU4 WM4 end. clear MU4 WM4.
    (*        (4): next := NS + (next - S): ld a2 = S->next ; sub a1,s0,a1 ; add a1,a1,a2 ; add a1,a1,1384 ; sd a1,160(s0) *)
    zstep. zstep. zstep. zstep. zstep.
    match type of N_NX with rw_cells _ _ _ [C8 (Z_to_bv 64 ?v)] =>
      replace v with (NS + (nx - S)) in N_NX by lia end.
    (* beqz s2: the window copy, when there is a window *)
    destruct (Z.eq_dec W 0) as [WZ|WNZ].
    - (*        (4): no window: beqz taken (+ 0x1c4) ; li a2,0 ; sd s2 -> copy->window ; j + 0xf0 ; sd s0 -> dest->state
         (a0 = dst since + 0x158) *)
      subst W. clear MUH4. zstep. bt BW.
      zstep. zstep. zstep. zstep.
      match goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        (*               speed: the size given as 7008 (as in the window branch), no full cbn over the unary CB 7008;
           lia over NS's bound and the dst / NS disjointness only *)
        assert (N_B5 : rw_cells psegs mm (NS + 168) [CB 7008 b5])
          by (eapply (rw_cells_transport_n _ _ _ _ _ 7008); [reflexivity| exact N_B5h| exact MUF4| exact WMF4|
                cbn [disjoint_from]; change (wlen 0 wbits) with 0; clear - N0 DJ3; lia])
      end.
      eapply K.
      + unfold WALL. exact MUA4.
      + exact WMA4.
      + exact MI4.
      + apply is_cells_split. repeat match goal with |- _ /\ _ => split end; assumption.
      + apply zs_cells_split. repeat match goal with |- _ /\ _ => split end; assumption.
      + intros H; exfalso; apply H; reflexivity.
    - (* a window: lwu a2 = whave ; ld a1 = S->window ; mv a0,s2 ; jal memcpy : memcpy(W, win, whave) *)
      destruct (WINP WNZ) as (WB15 & WH & WNH & WHL0 & WHL).
      assert (WHV : 0 <= whave < 2^32)
        by (pose proof (Z.pow_le_mono_r 2 wbits 23 ltac:(lia) ltac:(lia)) as PWM; change (2^23) with 8388608 in PWM;
            clear - WHL0 WHL PWM; lia).   (*               speed: lia over whave's bounds only *)
      assert (EH : hide ((dst + 112 <= win \/ win + 2^wbits <= dst) /\ (dst + 112 <= W \/ W + 2^wbits <= dst)
                 /\ (NS + 7176 <= win \/ win + 2^wbits <= NS) /\ (NS + 7176 <= W \/ W + 2^wbits <= NS)
                 /\ (W + 2^wbits <= S \/ S + 7176 <= W) /\ (W + 2^wbits <= win \/ win + 2^wbits <= W))) by exact (DJW WNZ).
      clear DJW WINP.
      (*               speed: the three facts by conj (tauto over the full context: 6.6 s) *)
      assert (DJh : hide ((dst + 112 <= S \/ S + 7176 <= dst) /\ (NS + 7176 <= src \/ src + 112 <= NS) /\ (NS + 7176 <= S \/ S + 7176 <= NS)))
        by (unfold hide; exact (conj DJ2 (conj DJ4 DJ5))).
      clear DJ2 DJ4 DJ5 I_LC I_DC I_NX.
      zstep. bf BW.
      zstep. rewrite (zx32_small whave) by lia.
      zstep. zstep. zstep.
      (*        (5): the memory here gets a name of its own (the patched text relies on the stepper's name m5) *)
      match goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into mW end.
      clear I_WB I_WIN I_WH.
      assert (PW1 : 0 < 2^wbits) by (apply Z.pow_pos_nonneg; lia).
      assert (PW2 : 2^wbits <= 2^23) by (apply Z.pow_le_mono_r; lia).
      assert (WL : wlen W wbits = 2^wbits) by (unfold wlen; rewrite (proj2 (Z.eqb_neq W 0) WNZ); reflexivity).
      rewrite WL in MUA4, MUF4.
      assert (WC5 : rw_cells psegs mW win [CB (Z.to_nat (2^wbits)) wb] /\ rw_cells psegs mW W [CB (Z.to_nat (2^wbits)) wbody]).
      { unfold hide in WC2, EH. destruct (WC2 WNZ) as [C1 C2]. destruct EH as (E1 & E2 & E3 & E4 & E5 & E6).
        split.
        - eapply rw_cells_transport_n; [apply cb_size; lia| exact C1| exact MUH4| exact WMF4| cbn [disjoint_from]; lia].
        - eapply rw_cells_transport_n; [apply cb_size; lia| exact C2| exact MUH4| exact WMF4| cbn [disjoint_from]; lia]. }
      clear WC2. destruct WC5 as [C1 C2].
      (*               speed: EH's sixth conjunct by projection (tauto over the full context: 12.1 s) *)
      assert (E6 : W + 2^wbits <= win \/ win + 2^wbits <= W) by (unfold hide in EH; exact (proj2 (proj2 (proj2 (proj2 (proj2 EH)))))).
      (* the grant's first whave bytes take the source window's; the rest stays *)
      assert (BLw : length wbody = Z.to_nat (2^wbits)) by (pose proof (rw_cells_wf _ _ _ C2) as WF; cbn in WF; tauto).
      assert (BLs : length wb = Z.to_nat (2^wbits)) by (pose proof (rw_cells_wf _ _ _ C1) as WF; cbn in WF; tauto).
      rewrite <- BLw in C2.
      destruct (H_uwrunP.cb_split3P mW W wbody 0 (Z.to_nat whave) C2 ltac:(lia)) as (WA & WMID & WCC).
      cbn [skipn firstn Nat.add] in WMID, WCC. rewrite Z.add_0_r in WMID, WCC. rewrite Z2Nat.id in WCC by lia.
      assert (SRCB : bytes_at psegs mW win (firstn (Z.to_nat whave) wb)).
      { pose proof (rw_cells_bytes_at _ _ _ _ C1) as BW0. cbn [cells_bytes cbytes] in BW0. rewrite app_nil_r in BW0.
        rewrite <- (firstn_skipn (Z.to_nat whave) wb) in BW0. apply bytes_at_app in BW0. exact (proj1 BW0). }
      eapply (H_uwrunP.memcpy_Z0P Q mW F fc) with (D := W) (Sr := win) (n := whave) (src := firstn (Z.to_nat whave) wb)
                                                (junk := firstn (Z.to_nat whave) wbody);
        [lia| lia| lia| lia| lia| exact SRCB| rewrite length_firstn; lia| exact WMID| lia| exact MI4|].
      intros t0c t1c t2c a1w a2w a3w a4w a5w a6w a7w t3c t4c t5c t6c m6 MU6 WM6 MI6 WC6 SRC6.
      clear C1 SRC6 MI4 SRCB WMID.
      replace (ret_pc (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0x1c0)))) with (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0x1c0)))
        by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      assert (WCC6 : rw_cells psegs m6 (W + whave) [CB (length wbody - 0 - Z.to_nat whave) (skipn (Z.to_nat whave) wbody)])
        by (eapply rw_cells_transport; [exact WCC| exact MU6| exact WM6| cbn; lia]).
      assert (WN6 : rw_cells psegs m6 W [CB (Z.to_nat (2^wbits)) (firstn (Z.to_nat whave) wb ++ skipn (Z.to_nat whave) wbody)]).
      { assert (LF : length (firstn (Z.to_nat whave) wb) = Z.to_nat whave) by (rewrite length_firstn; lia).
        replace (Z.to_nat (2^wbits))
          with (length (@nil byte ++ firstn (Z.to_nat whave) wb ++ skipn (Z.to_nat whave) wbody))
          by (rewrite !length_app, length_skipn, LF; cbn [length]; lia).
        apply (H_uwrunP.cb_merge3P m6 W [] (firstn (Z.to_nat whave) wb) (skipn (Z.to_nat whave) wbody)).
        - cbn [length]. apply H_uwrunP.rw_cells_CB0P. lia.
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
      (*        (4): mv a0,s4 ; li a2,0 ; sd s2 -> copy->window ; j + 0xf0 ; sd s0 -> dest->state *)
      zstep. zstep. zstep. zstep. zstep.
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
End T.
