(*        (seat of             , on loan to             )             A LABELLED TRIAL EDITION: NOT THE ROW OWNER's
   EDITION (the Orig row is           's), UNREAD. FOR THE ORIGINAL (issued zlib 1.4, no patch 02) inflateCopy AT THE
   PLAIN BUILD: the walk of all 116 instructions. THESE ARE THE NO-PATCH IMAGE's ADDRESSES; the delivered image
   (issued + 17) will move them, by the moving tool. Every address below is read against the listing
                                                 (md5         , inflateCopy =        , its l.15095-15211).
   Made from the patched tree's DP/Zi/ZiCopyWalkPProof.v e4611e62 (mmap-port's text, whose own header follows). WHAT
   DIFFERS, each place marked `      `:
   (R) the Require lines, by the moved texts' convention (DP -> Orig.DP, DslSpec.LibRepP -> Orig.DslSpec.LibRepP);
   (1) ONE NEW PREMISE of copy_walkP23, PROVISIONAL (      's form at UBSan): `(in_codes S lc <-> in_codes S dc)`,
       the source's lencode and distcode on the same side of its codes[]; under it the ISSUED law of the copy's
       distcode (ZiCopyP.rebase_issued_dist, what ZiCopyTailP.copy_tailP gives) is patch 02's (`issued_eq_02`), so
       the POST is the patched text's, unchanged; the proof names it LDh and rewrites after each copy_tailP call;
   (2) the original keeps dest in a0 and the return code in a2 (the patched: the other way), and ends with
       `mv a0,a2 ; ret`: copy_fail_tailP starts at + 0xf0 (`sd s0,56(a0)`) with a0 = dst, a2 = the code, and has one
       more step; each Z_OK epilogue has one more step;
   (3) the walk lines by the original's instructions (each commented): the entry guards are one instruction shorter
       (`li a2,-2`), the refused first zalloc leaves by + 0x124, the hooks return to + 0x84 / + 0xc0 / + 0xdc, memset
       to + 0x9c;
   (4) NOT changed, said because they are numbers computed from an image: the lines `assert (RAh : hide (.. <= 65536
       \/        <= ..)) by exact RA5` / RBh write rblock_range's static range as numbers; each is closed `by exact`
       from the Orig image's own fact, so a number that were not this image's could not build;
   (5) copy_walkP_proof and copy_walkP_ok (the laid layer-1 statement WITHOUT the premise) are LEFT OUT: they do not
       follow from the premised copy_walkP23; no text under Orig/DP or Orig/DslSpec of my trial tree names them (a
       content search over those two folders,           ).
   Every other line is the patched text. *)
(** * DP/Zi/ZiCopyWalkPProof: the proof of layer 1, [copy_walkP] (mmap-port, ZI_COPY_P; pc-inflate's split       ): the
    plain set-16 inflateCopy (109 instructions: the stream checks before the frame, the 64-byte frame, the state's
    zalloc, the window's, the three memcpys, patch 02's rebase of lencode / distcode, next) over HookRawP's three raw
    hook steps; [copy_walkP_ok] from malloc's and free's contracts. Started from pc-inflate's copy_walkU_proof via his
                   ; the walk re-cut by hand for the plain code. NEW.
    r2 (10-30, gap G2): the walk is proved as [copy_walkP23] (a window's wbits up to 23, plus the copy's grant ids and its
    form on Z_OK), and [copy_walkP] is derived from it. REPLACE. *)
(*                      (      G10, r2):       's item (4) numbers were the 11-15 image's static range in decimal
   (65536 =        ,        =        ), which rs2 (hex only) did not relabel; the r2 DP image ends at        . The four
   asserts RAh / RBh now write rblock_range's own terms AddrP.img_lo / AddrP.img_hi (r2 AddrP), so `by exact RA5` is
   checked against the r2 image. *)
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
(*        (R): the original program's image, address table, preservation kit, library representation and Zi texts *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From stdpp Require list_basics.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.   (* image-free tactics, as the plain arms use *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ZHooksD DslMonad DslPrimD DslZlibD LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (*      LibRepP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require Import HookRawP ZiCopyP ZiCopyWalkP. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp Require Import HookP.   (*      HookP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require F_fmt_fp_lib Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.   (* rw_cells_app *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require F_memcpy F_memset.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** a conditional branch the stepper left open: refute the taken / fallthrough side by lia *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require Import ZiCopyWalkPLem ZiCopyTailP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require HookRawPProof.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require H_updwinP H_uwrunP.   (* rw_cells_reshapeP, cb_split3P *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Api14.
(*                          speed (         step 1, proof-only): lia without zify_cheap_cleanup, as the 11-15 plain arms *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
(*     speed (              for G10): fresh_apart's `0 <= k` for a literal size or 2^wbits by computation, not by a
   full-context lia (its `ATOP <= SP` premise is the one fact ASPq) *)
Ltac nnkW := first [ apply Z.leb_le; reflexivity | apply Z.pow_nonneg; apply Z.leb_le; reflexivity | lia ].

(* zlib 1.4 (                 ): the STATEMENT below is at the 1.4 row and layout (as ZiCopyWalkP.copy_walkP: 13-argument
   is_cells, whave, Api14.inflateCopy14_m, the failure store into dest), and its second fact is now: the copy is the
   source with its two block ids set AND a window array that is the source's on [0, whave). *)
(** r2 (10-30, gap G2): [copy_walkP23] is [copy_walkP] with (1) a window's wbits up to 23, as srep_inf allows, and (2) two
    facts about the copy on Z_OK, from the pure run of inflateCopy_m: the grants are the copy's blocks, and the copy is
    the source with its two block ids set. [copy_walkP] follows from it (copy_walkP_proof below). *)
Section W23.
  Context {rc : runConstT}.
  Definition copy_walkP23 : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab : Z) (errv : word)
           (s : inflate_state) (src dst S win : Z) (z0 z1 dj b1 b2 b2' b3 b4 b5 wb : list byte)
           (opq mode wbits whave lc dc nx : Z),
      RHEAP st (LB ++ LBL) m -> lbl_rel (d_blocks d) LBL -> allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d ->
      rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZC_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + 2 < 2^31 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      ids_ok (d_blocks d) (d_alloc_n d) ->
      rw_cells psegs m src (zs_cells z0 S AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook opq z1) ->
      0 < src -> src + ZS_SIZE <= 2^47 -> src mod 8 = 0 -> rclient_range (LB ++ LBL) (bv_unsigned sp) src ZS_SIZE -> no_hookX src ZS_SIZE ->
      rw_cells psegs m S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5) ->
      0 < S -> S + IST_SIZE <= 2^47 -> S mod 8 = 0 -> rclient_range (LB ++ LBL) (bv_unsigned sp) S IST_SIZE -> no_hookX S IST_SIZE ->
      0 <= mode < 2^31 -> 0 <= wbits < 2^32 -> codes_lo S <= nx <= codes_lo S + CODE_SIZE * ENOUGH ->
      0 <= lc < 2^64 -> 0 <= dc < 2^64 ->
      (*        (1), PROVISIONAL (      's form at UBSan): the source's lencode and distcode are on the same side of
         its codes[]: under it the issued code's distcode (rebased under LENCODE's range test) is patch 02's *)
      (in_codes S lc <-> in_codes S dc) ->
      0 <= win ->
      (win <> 0 -> 0 <= wbits <= 23 /\ win + 2^wbits <= 2^47 /\ rw_cells psegs m win [CB (Z.to_nat (2^wbits)) wb]
                   /\ rclient_range (LB ++ LBL) (bv_unsigned sp) win (2^wbits) /\ no_hookX win (2^wbits)
                   /\ 0 <= whave <= 2^wbits) ->
      rw_cells psegs m dst [CB 112 dj] -> 0 < dst -> dst + ZS_SIZE <= 2^47 -> dst mod 8 = 0 ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) dst ZS_SIZE -> no_libX dst ZS_SIZE -> dst + ZS_SIZE <= ab ->
      (dst + ZS_SIZE <= src \/ src + ZS_SIZE <= dst) -> (dst + ZS_SIZE <= S \/ S + IST_SIZE <= dst) ->
      (win <> 0 -> dst + ZS_SIZE <= win \/ win + 2^wbits <= dst) ->
      is_mode s = mode -> is_wbits s = wbits -> is_whave s = whave -> (win = 0 <-> is_window_blk s = None) ->
      implM psegs (zliftD raw_malloc raw_free req_fa G0 (fun hk => Api14.inflateCopy14_m hk s) d) st
        (fun r st' ms' => let '(res, d') := r in let '(os, rcv) := res in
           exists (t0' t1' t2' a1 a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
                  (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 rcv) a1 a2' a3' a4' a5' a6' a7'
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR' (ret_pc ra) fc' None m' (seg_rom psegs)
             /\ frm0 fc'
             /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d')
             /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 2
             /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
             /\ lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st
             /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d'
             /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab
             /\ -2^31 <= rcv < 2^31
             /\ match os with
                | None => rcv <> Z_OK /\ nb = [] /\ NL = []
                          (* zlib 1.4: a failure stores dest->state = NULL *)
                          /\ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m'
                          /\ exists dj', rw_cells psegs m' dst [CB 112 dj']
                | Some s' =>
                    rcv = Z_OK /\ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m'
                    /\ Permutation.Permutation (map fst nb) (LibInvD.inf_blks s')
                    (* zlib 1.4: the copy's window array is the source's on [0, whave) only (SEQ's window clause) *)
                    /\ (exists (b : N) (ow : option N) (A : arr),
                          s' = iset_window (iset_window_blk (iset_self_blk s b) ow) A
                          /\ arr_len A = match ow with Some _ => 2^wbits | None => arr_len (is_window s) end
                          /\ (forall i, 0 <= i < whave -> arr_get A i = arr_get (is_window s) i))
                    /\ exists (blkS : block) (NS W' : Z),
                         bmap (nb ++ d_blocks d) (NL ++ LBL) (is_self_blk s') = Some blkS /\ NS = blk_addr blkS + HOOK_HDR
                         /\ In blkS NL /\ NS + IST_SIZE <= blk_addr blkS + blk_size blkS
                         /\ match is_window_blk s' with
                            | Some bw => exists blkW, bmap (nb ++ d_blocks d) (NL ++ LBL) bw = Some blkW
                                                      /\ W' = blk_addr blkW + HOOK_HDR
                                                      /\ In blkW NL /\ W' + 2^wbits <= blk_addr blkW + blk_size blkW
                            | None => W' = 0
                            end
                         /\ (W' = 0 <-> win = 0)
                         /\ (dst + ZS_SIZE <= NS \/ NS + IST_SIZE <= dst)
                         /\ (W' <> 0 -> (dst + ZS_SIZE <= W' \/ W' + 2^wbits <= dst) /\ (NS + IST_SIZE <= W' \/ W' + 2^wbits <= NS))
                         /\ rw_cells psegs m' NS
                              (is_cells dst mode b1 wbits b2 whave b2' W' b3 (rebase S NS lc) (rebase S NS dc) b4
                                 (NS + (nx - S)) b5)
                         /\ rw_cells psegs m' dst (zs_cells z0 NS AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook opq z1)
                         /\ (W' <> 0 -> exists wb', rw_cells psegs m' W' [CB (Z.to_nat (2^wbits)) wb']
                                                    /\ firstn (Z.to_nat whave) wb' = firstn (Z.to_nat whave) wb)
                end)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 src) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 AddrP.f_inflateCopy) fc None m (seg_rom psegs)).
End W23.

(** setting the self id of a state with no window is setting both ids *)
Lemma iset_window_none : forall s b, is_window_blk s = None -> iset_self_blk s b = iset_window_blk (iset_self_blk s b) None.
Proof. intros [] b H. cbn in H |- *. subst. reflexivity. Qed.

(** zlib 1.4: ... with its own window array kept (the form of copy_walkP23's second fact) *)
Lemma iset_window_none14 : forall s b, is_window_blk s = None ->
  iset_self_blk s b = iset_window (iset_window_blk (iset_self_blk s b) None) (is_window s).
Proof. intros [] b H. cbn in H |- *. subst. reflexivity. Qed.

(** ... and its blocks are the one grant *)
Lemma perm_self_none : forall s b (x : bptr * Z), is_window_blk s = None ->
  Permutation.Permutation (map fst [(b, x)]) (LibInvD.inf_blks (iset_self_blk s b)).
Proof. intros [] b x H. cbn in H |- *. subst. apply Permutation.Permutation_refl. Qed.

Section P.
  Context {rc : runConstT}.
  Hypothesis ZAD : zalloc_hook_denied.
  Hypothesis ZAG : zalloc_hook_granted.
  Hypothesis ZFR : zfree_hook_raw.

  (**        (2), THE ORIGINAL: every failure exit with dest <> NULL ends here: + 0xf0 (inflateCopy+0xa0) `sd s0,56(a0)` with
      s0 = 0 (dest->state = NULL), a0 = dst, a2 = the return code; the epilogue (seven loads; the frame's lowest 8
      bytes are not a save), `add sp,sp,64`, `mv a0,a2` (+ 0x114), ret (+ 0x118). dest keeps 112 writable bytes. At
      the end a0 = a2 = the code. (The patched: + 0xf8 `sd s0,56(a2)`, a0 = the code, a2 = dst, no `mv`.) *)
  Lemma copy_fail_tailP : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32) (SP lo dst rc : Z)
      (dj j0 : list byte) (x1 x8 x9 x18 x19 x20 x21 : word)
      (y1 gp tp t0 t1 t2 y9 a1 a3 a4 a5 a6 a7 y18 y19 y20 y21 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    stk psegs m lo (SP + -64) -> mem_inv psegs m -> lo + 64 <= SP -> SP <= 2^47 ->
    rw_cells psegs m (SP + -64) [CB 8 j0; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
    rw_cells psegs m dst [CB 112 dj] -> 0 < dst -> dst + 112 <= 2^47 -> (dst + 112 <= SP - 64 \/ SP <= dst) ->
    (forall (m' : mem) (dj' : list byte),
       munch [(dst + 56, dst + 64)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo SP ->
       rw_cells psegs m' dst [CB 112 dj'] ->
       Q (MS (mkR x1 (Z_to_bv 64 SP) gp tp t0 t1 t2 x8 x9 (Z_to_bv 64 rc) a1 (Z_to_bv 64 rc) a3 a4 a5 a6 a7
                 x18 x19 x20 x21 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (SP + -64)) gp tp t0 t1 t2 (Z_to_bv 64 0) y9 (Z_to_bv 64 dst) a1 (Z_to_bv 64 rc)
               a3 a4 a5 a6 a7 y18 y19 y20 y21 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0xf0))) fc None m (seg_rom psegs)).
  Proof.
    intros until t6. intros ST MI LO SPH FR DST D0 DH DA K.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (LD : length dj = 112%nat) by (pose proof (rw_cells_wf _ _ _ DST) as WF; cbn in WF; tauto).
    rewrite <- LD in DST.
    destruct (H_uwrunP.cb_split3P m dst dj 56 8 DST ltac:(lia)) as (D1 & D2 & D3).
    change (Z.of_nat 56) with 56 in D2, D3. change (Z.of_nat 8) with 8 in D3.
    replace (dst + 56 + 8) with (dst + 64) in D3 by lia.
    pose proof (munch_refl [(dst + 56, dst + 64)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (*        (2): sd s0,56(a0) ; seven loads ; add sp ; mv a0,a2 ; ret *)
    zstep.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST SP. zstep. zstep. zstep.
    apply evt_done.
    match goal with
    | A : rw_cells psegs ?mm dst ?c1, B : rw_cells psegs ?mm (dst + 56) ?c2, C : rw_cells psegs ?mm (dst + 64) ?c3 |- _ =>
        assert (GL : rw_cells psegs mm dst (c1 ++ c2 ++ c3))
          by (apply (proj2 (rw_cells_app psegs _ _ _ _)); split; [exact A|];
              apply (proj2 (rw_cells_app psegs _ _ _ _)); cbn [cells_size csize]; rewrite ?Nat.add_0_r;
              change (Z.of_nat 56) with 56; change (Z.of_nat 8) with 8;
              replace (dst + 56 + 8) with (dst + 64) by lia; split; [exact B| exact C]);
        eapply (K mm (cells_bytes (c1 ++ c2 ++ c3))); [exact MU| exact WM| assumption| exact ST|];
        eapply H_updwinP.rw_cells_reshapeP; [exact GL| cbn [cells_bytes cbytes app]; rewrite ?app_nil_r; reflexivity| |]
    end.
    - cbn [cells_size csize app Nat.add]. rewrite LD. reflexivity.
    - cbn [cells_wf cell_wf cells_bytes cbytes app]. split; [| exact I].
      rewrite ?app_nil_r, !length_app, length_firstn, length_skipn, LD. cbn. reflexivity.
  Qed.

  (** zlib 1.4: what a write into dest's 112 bytes keeps: the heap,          's cells, errno, the auxv cell; and it
      is an rpres over ccX dst. (The failure exits store dest->state = NULL after the last hook call.) *)
  Lemma dst_munch_keeps : forall (st : PState) (L : list block) (m m' : mem) (dd : DS) (errv : word) (ab SP dst : Z),
    RHEAP st L m -> allocinj_cells psegs PAEF_BLOCK PAEF_EXT m dd -> rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab ->
    munch [(dst, dst + 112)] m m' -> wmono psegs m m' ->
    rclient_range L SP dst 112 -> ATOP <= SP -> no_libX dst 112 -> 0 < dst -> dst + 112 <= ab ->
    RHEAP st L m' /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' dd /\ rw_cells psegs m' RERRNO [C4 errv] /\ rauxv_ok m' ab
    /\ rpres L SP (ccX dst) m m'.
  Proof.
    intros st L m m' dd errv ab SP dst HP ALLOCINJ ERR AUX MU WM DR AS DX D0 DAB.
    pose proof (rclient_range_statics _ _ _ _ _ _ HP DR ltac:(lia) AS) as (DE & DA).
    assert (APB : dst + 112 <= PAEF_BLOCK \/ PAEF_BLOCK + 24 <= dst)
      by (apply apart_of_pointwise; [lia| lia|]; intros a Ha Hb; apply (DX a Ha); right; left; exact Hb).
    assert (APE : dst + 112 <= PAEF_EXT \/ PAEF_EXT + 4096 <= dst)
      by (apply apart_of_pointwise; [lia| lia|]; intros a Ha Hb; apply (DX a Ha); right; right; exact Hb).
    destruct ALLOCINJ as (AR & NC & EL & (rest & RL & EXT)).
    unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT, APB, APE. unfold RERRNO in ERR, DE. unfold RAUXV_CELL in DA.
    split; [eapply RMalloc_ifaceP.RHEAP_frame_proof;
              [exact HP| exact MU| exact WM| constructor; [apply (rclient_range_wok L SP); [exact AS| lia| exact DR]| constructor]]|].
    split.
    { unfold allocinj_cells, PAEF_BLOCK, PAEF_EXT.
      split; [eapply rw_cells_transport; [exact AR| exact MU| exact WM| cbn [disjoint_from]; simpl_sizes; lia]|].
      split; [eapply rw_cells_transport; [exact NC| exact MU| exact WM| cbn [disjoint_from]; simpl_sizes; lia]|].
      split; [eapply rw_cells_transport; [exact EL| exact MU| exact WM| cbn [disjoint_from]; simpl_sizes; lia]|].
      exists rest. split; [exact RL|].
      eapply (rw_cells_transport_n _ _ _ _ _ 4096); [reflexivity| exact EXT| exact MU| exact WM| cbn [disjoint_from]; lia]. }
    split; [unfold RERRNO; eapply rw_cells_transport; [exact ERR| exact MU| exact WM| cbn [disjoint_from]; simpl_sizes; lia]|].
    split; [eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM| unfold RAUXV_CELL; constructor; [cbn [fst snd]; lia| constructor]]|].
    eapply rpres_of_munch'; [exact MU| exact WM|].
    intros a Ha HC HX. cbn [outside]. split; [| exact I]. intros Hin. apply HX. left. unfold ZS_SIZE. exact Hin.
  Qed.

  (** zlib 1.4: what a write inside a live block keeps (memset over the copy's block, between the two zallocs) *)
  Lemma blk_munch_keeps : forall (st : PState) (L : list block) (m m' : mem) (dd : DS) (errv : word) (ab : Z)
      (b : block) (wl wh : Z),
    RHEAP st L m -> allocinj_cells psegs PAEF_BLOCK PAEF_EXT m dd -> rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab ->
    munch [(wl, wh)] m m' -> wmono psegs m m' ->
    In b L -> blk_addr b <= wl -> wh <= blk_addr b + blk_size b -> ATOP <= ab ->
    RHEAP st L m' /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' dd /\ rw_cells psegs m' RERRNO [C4 errv] /\ rauxv_ok m' ab.
  Proof.
    intros st L m m' dd errv ab b wl wh HP ALLOCINJ ERR AUX MU WM Hb BL BH AAB.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (R1 & R2 & R3 & R4 & R5).
    destruct ALLOCINJ as (AR & NC & EL & (rest & RL & EXT)).
    unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT.
    unfold RERRNO, RAUXV_CELL, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP in *.
    split; [eapply RMalloc_ifaceP.RHEAP_frame_proof;
              [exact HP| exact MU| exact WM| constructor; [right; right; exists b; split; [exact Hb| cbn [fst snd]; lia]| constructor]]|].
    split.
    { unfold allocinj_cells, PAEF_BLOCK, PAEF_EXT.
      split; [eapply rw_cells_transport; [exact AR| exact MU| exact WM| cbn [disjoint_from]; simpl_sizes; lia]|].
      split; [eapply rw_cells_transport; [exact NC| exact MU| exact WM| cbn [disjoint_from]; simpl_sizes; lia]|].
      split; [eapply rw_cells_transport; [exact EL| exact MU| exact WM| cbn [disjoint_from]; simpl_sizes; lia]|].
      exists rest. split; [exact RL|].
      eapply (rw_cells_transport_n _ _ _ _ _ 4096); [reflexivity| exact EXT| exact MU| exact WM| cbn [disjoint_from]; lia]. }
    split; [eapply rw_cells_transport; [exact ERR| exact MU| exact WM| cbn [disjoint_from]; simpl_sizes; lia]|].
    eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
    unfold RAUXV_CELL, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP. constructor; [cbn [fst snd]; lia| constructor].
  Qed.

  (** memset_spec with Z arguments, a zero fill, and the post handed to a continuation (as ZiCopyWalkPLem.memcpy_Z) *)
  Lemma memset_Z0 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (D n : Z) (junk : list byte),
    0 <= D -> D + n <= 2^64 -> 0 < n < 2^64 ->
    rw_cells psegs m D [CB (Z.to_nat n) junk] -> mem_inv psegs m ->
    (forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
       munch [(D, D + n)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' D [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))] ->
       evt psegs Q (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 D) a1' a2' a3' a4' a5' a6' a7'
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (ret_pc ra) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 0) (Z_to_bv 64 n) a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrP.f_memset) fc None m (seg_rom psegs)).
  Proof.
    intros until junk. intros D0 DH N0 DST MI K.
    eapply evt_cut.
    { eapply D17b.DP.F_memset.memset_spec with (junk := junk);
        rewrite ?(unsigned_lit D), ?(unsigned_lit n) by lia; [exact DST| exact MI]. }
    cbv beta. intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU & WM & MI' & DC).
    subst ms'. rewrite ?(unsigned_lit D), ?(unsigned_lit n), ?(unsigned_lit 0) in * by lia.
    change (0 mod 256) with 0 in DC.
    eapply K; eassumption.
  Qed.

  (** copy_P4_post:      split of the walk lemma copy_walkP23_proof (              for G10): the proof text at that cut as a
      named lemma; premises = the context entries at the cut, in context order, with their context names (a
      let-bound name is a variable and its equation). Generated by             's                         (copy)
      from a Show dump. *)
  Lemma copy_P4_post :
    forall (d : DS)
      (st : PState)
      (LB : list block)
      (LBL : list block)
      (m : mem)
      (ra : word)
      (sp : word)
      (gp : word)
      (tp : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (s0 : word)
      (s1 : word)
      (a2 : word)
      (a3 : word)
      (a4 : word)
      (a5 : word)
      (a6 : word)
      (a7 : word)
      (s2 : word)
      (s3 : word)
      (s4 : word)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (lo : Z)
      (ab : Z)
      (errv : word)
      (s : inflate_state)
      (src : Z)
      (dst : Z)
      (S : Z)
      (win : Z)
      (z0 : list byte)
      (z1 : list byte)
      (dj : list byte)
      (b1 : list byte)
      (b2 : list byte)
      (b2' : list byte)
      (b3 : list byte)
      (b4 : list byte)
      (b5 : list byte)
      (wb : list byte)
      (opq : Z)
      (mode : Z)
      (wbits : Z)
      (whave : Z)
      (lc : Z)
      (dc : Z)
      (nx : Z)
      (HP : RHEAP st (LB ++ LBL) m)
      (LBL0 : DslSpec.LibRepP.lbl_rel (d_blocks d) LBL)
      (m1 : mem)
      (AR : rw_cells psegs m1 AddrP.d_allocinj_armed [C1 (Z_to_bv 8 1)])
      (NC : rw_cells psegs m1 (AddrP.d_allocinj_armed + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))])
      (EL : rw_cells psegs m1 (AddrP.d_allocinj_armed + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))])
      (rest : list byte)
      (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat)
      (EXT : rw_cells psegs m1 AddrP.d_allocinj_ext [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])
      (ERR : rw_cells psegs m1 (addr! (AddrP.d_builtin_tls + 0x24)) [C4 errv])
      (AUX : rauxv_ok m ab)
      (MI : mem_inv psegs m1)
      (ATL : ATOP <= lo)
      (LOSP : lo + 16384 <= bv_unsigned sp)
      (SPAB : bv_unsigned sp <= ab)
      (AB : ab <= 2 ^ 47)
      (SP16 : bv_unsigned sp mod 16 = 0)
      (TP : tp = Z_to_bv 64 RATP)
      (RAE : bv_unsigned ra mod 2 = 0)
      (FRM : frm0 fc)
      (SCH : 0 <= d_sched32 d < 2 ^ 32)
      (AN0 : 0 <= d_alloc_n d)
      (AN1 : d_alloc_n d + 2 < 2 ^ 31)
      (CFG : Forall (fun b : Z => 0 <= b < 256) (d_cfg d))
      (IDS : ids_ok (d_blocks d) (d_alloc_n d))
      (SRC0 : 0 < src)
      (SRCH : src + 112 <= 2 ^ 47)
      (SRC8 : src mod 8 = 0)
      (SRCR : rclient_range (LB ++ LBL) (bv_unsigned sp) src 112)
      (SRCX : no_hookX src 112)
      (S0 : 0 < S)
      (SH47 : S + 7176 <= 2 ^ 47)
      (S8 : S mod 8 = 0)
      (SR : rclient_range (LB ++ LBL) (bv_unsigned sp) S 7176)
      (SX : no_hookX S 7176)
      (MD : 0 <= mode < 2 ^ 31)
      (WBR : 0 <= wbits < 2 ^ 32)
      (NX : codes_lo S <= nx <= codes_lo S + CODE_SIZE * ENOUGH)
      (LCR : 0 <= lc < 2 ^ 64)
      (DCR : 0 <= dc < 2 ^ 64)
      (WIN0 : 0 <= win)
      (DST0 : 0 < dst)
      (DSTH : dst + 112 <= 2 ^ 47)
      (DST8 : dst mod 8 = 0)
      (DSTR : rclient_range (LB ++ LBL) (bv_unsigned sp) dst 112)
      (DSTX : no_libX dst 112)
      (DSTA : dst + 112 <= ab)
      (DJ3 : win <> 0 -> dst + 112 <= win \/ win + 2 ^ wbits <= dst)
      (HMD : is_mode s = mode)
      (HWB : is_wbits s = wbits)
      (HWH : is_whave s = whave)
      (wbk : Prog.blk)
      (HIWB : is_window_blk s = Some wbk)
      (HWIN : win = 0 <-> Some wbk = None)
      (LDh : hide (in_codes S lc <-> in_codes S dc))
      (AL : 140735332483072 <= ATOP)
      (ZSB : 0 <= src /\ src + 112 <= 2 ^ 64)
      (ISB : 0 <= S /\ S + 7176 <= 2 ^ 64)
      (ASPq : ATOP <= bv_unsigned sp)
      (DSB : 0 <= dst /\ dst + 112 <= 2 ^ 64)
      (DISJ : hide ((bv_unsigned sp <= src \/ src + 112 <= ATOP) /\ (bv_unsigned sp <= S \/ S + 7176 <= ATOP) /\ (bv_unsigned sp <= dst \/ dst + 112 <= ATOP) /\ (dst + 112 <= src \/ src + 112 <= dst) /\ (dst + 112 <= S \/ S + 7176 <= dst)))
      (MU : munch [(bv_unsigned sp + -64, bv_unsigned sp)] m m1)
      (WM : wmono psegs m m1)
      (ST : stk psegs m1 lo (bv_unsigned sp + -64))
      (junk : list byte)
      (CHK : 16180 <= mode <= 16211)
      (B0 : 16180 <= mode)
      (B1 : mode <= 16211)
      (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) = bv_unsigned sp - 64)
      (HPR1 : hook_preR d st (LB ++ LBL) m1 errv (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0x84))) (Z_to_bv 64 (bv_unsigned sp + -64)) tp fc lo ab)
      (GB1 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false)
      (WNZ : win <> 0)
      (WB15 : 0 <= wbits <= 23)
      (WINH : win + 2 ^ wbits <= 2 ^ 47)
      (WRANGE : rclient_range (LB ++ LBL) (bv_unsigned sp) win (2 ^ wbits))
      (WNX : no_hookX win (2 ^ wbits))
      (WHV : 0 <= whave <= 2 ^ wbits)
      (PW1 : 0 < 2 ^ wbits)
      (PW2 : 2 ^ wbits <= 2 ^ 23)
      (GB2 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (m32 (d_alloc_n d + 1)) = false)
      (q1 : bptr)
      (pst3 : PState)
      (ms3 : machine_state)
      (HR : evt psegs (fun ms'' : machine_state => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (A : Z), ms'' = MS (mkR (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0x84))) (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0' t1' t2' s0 (Z_to_bv 64 S) (Z_to_bv 64 (A + 32)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 7176) (Z_to_bv 64 src) (Z_to_bv 64 dst) s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0x84)))) fc' None m' (seg_rom psegs) /\ frm0 fc' /\ RHEAP pst3 ((q1, A, req_fa 1 7176) :: LB ++ LBL) m' /\ ps_so pst3 = ps_so st /\ rw_cells psegs m' A [C8 (Z_to_bv 64 (1 * 7176))] /\ (exists body : list byte, rw_cells psegs m' (A + 32) [CB (Z.to_nat (1 * 7176)) body]) /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' (dd_tick d) /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64))) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64))) hook_X m1 m') ms3)
      (t0' : word)
      (t1' : word)
      (t2' : word)
      (a1' : word)
      (a2' : word)
      (a3' : word)
      (a4' : word)
      (a5' : word)
      (a6' : word)
      (a7' : word)
      (t3' : word)
      (t4' : word)
      (t5' : word)
      (t6' : word)
      (FR' : bvmap 5 word)
      (fc' : bv 32)
      (m3 : mem)
      (errv3 : word)
      (A1 : Z)
      (FRM3 : frm0 fc')
      (SO3 : ps_so pst3 = ps_so st)
      (HDR1 : rw_cells psegs m3 A1 [C8 (Z_to_bv 64 (1 * 7176))])
      (RP3 : rpres (LB ++ LBL) (bv_unsigned sp - 64) hook_X m1 m3)
      (RA1 : 0 < A1)
      (RA2 : A1 mod 16 = 0)
      (RA3 : 0 <= 32 + 1 * 7176)
      (RA4 : A1 + (32 + 1 * 7176) <= ATOP)
      (RAh : hide (A1 + (32 + 1 * 7176) <= 65536 \/ AddrP.img_hi <= A1))
      (t0z : word)
      (t1z : word)
      (t2z : word)
      (a1z : word)
      (a2z : word)
      (a3z : word)
      (a4z : word)
      (a5z : word)
      (a6z : word)
      (a7z : word)
      (t3z : word)
      (t4z : word)
      (t5z : word)
      (t6z : word)
      (m3z : mem)
      (MUz : munch [(A1 + 32, A1 + 32 + 7176)] m3 m3z)
      (WMz : wmono psegs m3 m3z)
      (MI3 : mem_inv psegs m3z)
      (body1 : list byte)
      (RPm : rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m3 m3z)
      (ST3 : stk psegs m3z lo (bv_unsigned sp - 64))
      (HP3 : RHEAP pst3 ((q1, A1, req_fa 1 7176) :: LB ++ LBL) m3z)
      (AEF3 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m3z (dd_tick d))
      (ERR3 : rw_cells psegs m3z RERRNO [C4 errv3])
      (AUX3 : rauxv_ok m3z ab)
      (q2 : bptr)
      (pst4 : PState)
      (ms5 : machine_state)
      (HR2 : evt psegs (fun ms'' : machine_state => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (A : Z), ms'' = MS (mkR (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0xc0))) (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0' t1' t2' (Z_to_bv 64 (A1 + 32)) (Z_to_bv 64 S) (Z_to_bv 64 (A + 32)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 7176) (Z_to_bv 64 src) (Z_to_bv 64 dst) s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0xc0)))) fc' None m' (seg_rom psegs) /\ frm0 fc' /\ RHEAP pst4 ((q2, A, req_fa (2 ^ wbits) 1) :: (q1, A1, req_fa 1 7176) :: LB ++ LBL) m' /\ ps_so pst4 = ps_so pst3 /\ rw_cells psegs m' A [C8 (Z_to_bv 64 (2 ^ wbits * 1))] /\ (exists body : list byte, rw_cells psegs m' (A + 32) [CB (Z.to_nat (2 ^ wbits * 1)) body]) /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' (dd_tick (dd_tick d)) /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64))) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ rpres ((q1, A1, req_fa 1 7176) :: LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64))) hook_X m3z m') ms5)
      (t0'' : word)
      (t1'' : word)
      (t2'' : word)
      (a1'' : word)
      (a2'' : word)
      (a3'' : word)
      (a4'' : word)
      (a5'' : word)
      (a6'' : word)
      (a7'' : word)
      (t3'' : word)
      (t4'' : word)
      (t5'' : word)
      (t6'' : word)
      (FR'' : bvmap 5 word)
      (fc'' : bv 32)
      (m4 : mem)
      (errv4 : word)
      (A2 : Z)
      (FRM4 : frm0 fc'')
      (HP4 : RHEAP pst4 ((q2, A2, req_fa (2 ^ wbits) 1) :: (q1, A1, req_fa 1 7176) :: LB ++ LBL) m4)
      (SO4 : ps_so pst4 = ps_so pst3)
      (body2 : list byte)
      (AEF4 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m4 (dd_tick (dd_tick d)))
      (MI4 : mem_inv psegs m4)
      (ERR4 : rw_cells psegs m4 RERRNO [C4 errv4])
      (AUX4 : rauxv_ok m4 ab)
      (RP4 : rpres ((q1, A1, req_fa 1 7176) :: LB ++ LBL) (bv_unsigned sp - 64) hook_X m3z m4)
      (RB1 : 0 < A2)
      (RB2 : A2 mod 16 = 0)
      (RB3 : 0 <= 32 + 2 ^ wbits * 1)
      (RB4 : A2 + (32 + 2 ^ wbits * 1) <= ATOP)
      (RBh : hide (A2 + (32 + 2 ^ wbits * 1) <= 65536 \/ AddrP.img_hi <= A2))
      (FAh : hide ((A1 + (32 + 1 * 7176) <= src \/ src + 112 <= A1) /\ (A1 + (32 + 1 * 7176) <= S \/ S + 7176 <= A1) /\ (A1 + (32 + 1 * 7176) <= dst \/ dst + 112 <= A1) /\ (A1 + (32 + 1 * 7176) <= win \/ win + 2 ^ wbits <= A1)))
      (FBh : hide ((A2 + (32 + 2 ^ wbits * 1) <= src \/ src + 112 <= A2) /\ (A2 + (32 + 2 ^ wbits * 1) <= S \/ S + 7176 <= A2) /\ (A2 + (32 + 2 ^ wbits * 1) <= dst \/ dst + 112 <= A2) /\ (A2 + (32 + 2 ^ wbits * 1) <= win \/ win + 2 ^ wbits <= A2) /\ (A2 + (32 + 2 ^ wbits * 1) <= A1 \/ A1 + (32 + 1 * 7176) <= A2)))
      (LWB : length wb = Z.to_nat (2 ^ wbits))
      (ra5 : word)
      (t05 : word)
      (t15 : word)
      (t25 : word)
      (a25 : word)
      (a35 : word)
      (a45 : word)
      (a55 : word)
      (a65 : word)
      (a75 : word)
      (t35 : word)
      (t45 : word)
      (t55 : word)
      (t65 : word)
      (m5 : mem)
      (MUT : munch [(dst, dst + 112); (A1 + 32, A1 + 32 + 7176); (A2 + 32, A2 + 32 + 2 ^ wbits)] m4 m5)
      (WMT : wmono psegs m4 m5)
      (MIT : mem_inv psegs m5)
      (NSC : rw_cells psegs m5 (A1 + 32) (is_cells dst mode b1 wbits b2 whave b2' (A2 + 32) b3 (rebase S (A1 + 32) lc) (rebase S (A1 + 32) dc) b4 (A1 + 32 + (nx - S)) b5))
      (DSC : rw_cells psegs m5 dst (zs_cells z0 (A1 + 32) AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook opq z1))
      (WCC : rw_cells psegs m5 (A2 + 32) [CB (Z.to_nat (2 ^ wbits)) (firstn (Z.to_nat whave) wb ++ skipn (Z.to_nat whave) body2)])
      (ST5 : stk psegs m5 lo (bv_unsigned sp)),
    exists (t0'0 t1'0 t2'0 a1 a2'0 a3'0 a4'0 a5'0 a6'0 a7'0 t3'0 t4'0 t5'0 t6'0 : word) (FR'0 : bvmap 5 word) (fc'0 : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t65) TEmpty) (Some a55) TEmpty) (Some t25) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a25) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a75) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t05) (TNode (TNode TEmpty (Some s5) TEmpty) (Some a35) (TNode TEmpty (Some t45) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a65) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some z64) (TNode TEmpty (Some t35) TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some z64) (TNode TEmpty (Some s10) TEmpty)) (Some t15) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a45) (TNode TEmpty (Some t55) TEmpty))))) FR'' (ret_pc ra) fc'' None m5 (seg_rom psegs) = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6'0) TEmpty) (Some a5'0) TEmpty) (Some t2'0) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7'0) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0'0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3'0) (TNode TEmpty (Some t4'0) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6'0) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2'0) (TNode TEmpty (Some t3'0) TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 Z_OK)) (TNode TEmpty (Some s10) TEmpty)) (Some t1'0) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4'0) (TNode TEmpty (Some t5'0) TEmpty))))) FR'0 (ret_pc ra) fc'0 None m' (seg_rom psegs) /\ frm0 fc'0 /\ sd_alloc_n ((), sd_blocks (Some q2, sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2)).2 ((Z.to_N (m32 (d_alloc_n d + 1)), (q2, req_fa (2 ^ wbits) 1)) :: d_blocks (Some q2, sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2)).2)).2 (zg_tick (Some (Z.to_N (m32 (d_alloc_n d + 1)), G0 (m32 (d_alloc_n d + 1))), {| zg_tick := m32 (m32 (d_alloc_n d + 1) + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (m32 (d_alloc_n d + 1))) (req_fa (2 ^ wbits) 1); ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}).2) = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n (sd_alloc_n ((), sd_blocks (Some q2, sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2)).2 ((Z.to_N (m32 (d_alloc_n d + 1)), (q2, req_fa (2 ^ wbits) 1)) :: d_blocks (Some q2, sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2)).2)).2 (zg_tick (Some (Z.to_N (m32 (d_alloc_n d + 1)), G0 (m32 (d_alloc_n d + 1))), {| zg_tick := m32 (m32 (d_alloc_n d + 1) + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (m32 (d_alloc_n d + 1))) (req_fa (2 ^ wbits) 1); ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}).2))) /\ d_alloc_n d <= d_alloc_n (sd_alloc_n ((), sd_blocks (Some q2, sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2)).2 ((Z.to_N (m32 (d_alloc_n d + 1)), (q2, req_fa (2 ^ wbits) 1)) :: d_blocks (Some q2, sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2)).2)).2 (zg_tick (Some (Z.to_N (m32 (d_alloc_n d + 1)), G0 (m32 (d_alloc_n d + 1))), {| zg_tick := m32 (m32 (d_alloc_n d + 1) + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (m32 (d_alloc_n d + 1))) (req_fa (2 ^ wbits) 1); ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}).2)) <= d_alloc_n d + 2 /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n (sd_alloc_n ((), sd_blocks (Some q2, sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2)).2 ((Z.to_N (m32 (d_alloc_n d + 1)), (q2, req_fa (2 ^ wbits) 1)) :: d_blocks (Some q2, sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2)).2)).2 (zg_tick (Some (Z.to_N (m32 (d_alloc_n d + 1)), G0 (m32 (d_alloc_n d + 1))), {| zg_tick := m32 (m32 (d_alloc_n d + 1) + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (m32 (d_alloc_n d + 1))) (req_fa (2 ^ wbits) 1); ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}).2))) /\ List.NoDup (map fst nb) /\ DslSpec.LibRepP.lbl_rel nb NL /\ RHEAP pst4 (LB ++ NL ++ LBL) m' /\ ps_so pst4 = ps_so st /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' (sd_alloc_n ((), sd_blocks (Some q2, sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2)).2 ((Z.to_N (m32 (d_alloc_n d + 1)), (q2, req_fa (2 ^ wbits) 1)) :: d_blocks (Some q2, sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2)).2)).2 (zg_tick (Some (Z.to_N (m32 (d_alloc_n d + 1)), G0 (m32 (d_alloc_n d + 1))), {| zg_tick := m32 (m32 (d_alloc_n d + 1) + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (m32 (d_alloc_n d + 1))) (req_fa (2 ^ wbits) 1); ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}).2)) /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ - (2147483648) <= Z_OK < 2147483648 /\ Z_OK = Z_OK /\ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' /\ Permutation.Permutation (map fst nb) (inf_blks (iset_window (iset_window_blk (iset_self_blk s (Z.to_N (d_alloc_n d))) (Some (Z.to_N (m32 (d_alloc_n d + 1))))) (arr_blit (iarr_u8_of (G0 (m32 (d_alloc_n d + 1))) 0 (2 ^ wbits)) 0 (is_window s) 0 (is_whave s)))) /\ (exists (b : N) (ow : option N) (A : arr), iset_window (iset_window_blk (iset_self_blk s (Z.to_N (d_alloc_n d))) (Some (Z.to_N (m32 (d_alloc_n d + 1))))) (arr_blit (iarr_u8_of (G0 (m32 (d_alloc_n d + 1))) 0 (2 ^ wbits)) 0 (is_window s) 0 (is_whave s)) = iset_window (iset_window_blk (iset_self_blk s b) ow) A /\ arr_len A = match ow with | Some _ => 2 ^ wbits | None => arr_len (is_window s) end /\ forall i : Z, 0 <= i < whave -> arr_get A i = arr_get (is_window s) i) /\ exists (blkS : block) (NS W' : Z), DslSpec.LibRepP.bmap (nb ++ d_blocks d) (NL ++ LBL) (is_self_blk (iset_window (iset_window_blk (iset_self_blk s (Z.to_N (d_alloc_n d))) (Some (Z.to_N (m32 (d_alloc_n d + 1))))) (arr_blit (iarr_u8_of (G0 (m32 (d_alloc_n d + 1))) 0 (2 ^ wbits)) 0 (is_window s) 0 (is_whave s)))) = Some blkS /\ NS = blk_addr blkS + 32 /\ In blkS NL /\ NS + 7176 <= blk_addr blkS + blk_size blkS /\ match is_window_blk (iset_window (iset_window_blk (iset_self_blk s (Z.to_N (d_alloc_n d))) (Some (Z.to_N (m32 (d_alloc_n d + 1))))) (arr_blit (iarr_u8_of (G0 (m32 (d_alloc_n d + 1))) 0 (2 ^ wbits)) 0 (is_window s) 0 (is_whave s))) with | Some bw => exists blkW : block, DslSpec.LibRepP.bmap (nb ++ d_blocks d) (NL ++ LBL) bw = Some blkW /\ W' = blk_addr blkW + 32 /\ In blkW NL /\ W' + 2 ^ wbits <= blk_addr blkW + blk_size blkW | None => W' = 0 end /\ (W' = 0 <-> win = 0) /\ (dst + 112 <= NS \/ NS + 7176 <= dst) /\ (W' <> 0 -> (dst + 112 <= W' \/ W' + 2 ^ wbits <= dst) /\ (NS + 7176 <= W' \/ W' + 2 ^ wbits <= NS)) /\ rw_cells psegs m' NS (is_cells dst mode b1 wbits b2 whave b2' W' b3 (rebase S NS lc) (rebase S NS dc) b4 (NS + (nx - S)) b5) /\ rw_cells psegs m' dst (zs_cells z0 NS AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook opq z1) /\ (W' <> 0 -> exists wb' : list byte, rw_cells psegs m' W' [CB (Z.to_nat (2 ^ wbits)) wb'] /\ firstn (Z.to_nat whave) wb' = firstn (Z.to_nat whave) wb).
  Proof.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH wbk HIWB HWIN LDh AL ZSB ISB ASPq DSB DISJ MU WM ST junk CHK B0 B1 USP HPR1 GB1 WNZ WB15 WINH WRANGE WNX WHV PW1 PW2 GB2 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 errv3 A1 FRM3 SO3 HDR1 RP3 RA1 RA2 RA3 RA4 RAh t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z m3z MUz WMz MI3 body1 RPm ST3 HP3 AEF3 ERR3 AUX3 q2 pst4 ms5 HR2 t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' FR'' fc'' m4 errv4 A2 FRM4 HP4 SO4 body2 AEF4 MI4 ERR4 AUX4 RP4 RB1 RB2 RB3 RB4 RBh FAh FBh LWB ra5 t05 t15 t25 a25 a35 a45 a55 a65 a75 t35 t45 t55 t65 m5 MUT WMT MIT NSC DSC WCC ST5.
             (* the POST *)
             pose proof (rclient_range_statics _ _ _ _ _ _ HP DSTR ltac:(lia) ltac:(lia)) as (DE & DA).
             assert (DA1 : dst + 112 <= PAEF_BLOCK \/ PAEF_BLOCK + 24 <= dst)
               by (apply apart_of_pointwise; [lia| lia| intros a Ha Hb; apply (DSTX a Ha); right; left; exact Hb]).
             assert (DA2 : dst + 112 <= PAEF_EXT \/ PAEF_EXT + 4096 <= dst)
               by (apply apart_of_pointwise; [lia| lia| intros a Ha Hb; apply (DSTX a Ha); right; right; exact Hb]).
             assert (STh : hide ((dst + 112 <= RERRNO \/ RERRNO + 4 <= dst) /\ (dst + 112 <= RAUXV_CELL \/ RAUXV_CELL + 8 <= dst)
                                 /\ (dst + 112 <= PAEF_BLOCK \/ PAEF_BLOCK + 24 <= dst) /\ (dst + 112 <= PAEF_EXT \/ PAEF_EXT + 4096 <= dst)))
               by (unfold hide; exact (conj DE (conj DA (conj DA1 DA2)))).
             clear DE DA DA1 DA2.
             destruct AEF4 as (AR4 & NC4 & EL4 & (rest4 & RL4 & EXT4)). unfold dd_tick in *.
             unfold PAEF_BLOCK, PAEF_EXT in AR4, NC4, EL4, EXT4, STh. unfold RERRNO in ERR4, STh. unfold RAUXV_CELL in STh.
             assert (AR5 : rw_cells psegs m5 (addr! PAEF_BLOCK) [C1 (Z_to_bv 8 1)])
               by (unfold hide in STh, RAh, RBh; destruct STh as (_ & _ & S3 & _);
                   eapply rw_cells_transport; [exact AR4| exact MUT| exact WMT| cbn [disjoint_from]; simpl_sizes; lia]).
             match type of NC4 with rw_cells _ _ ?X ?cs => assert (NC5 : rw_cells psegs m5 X cs)
               by (unfold hide in STh, RAh, RBh; destruct STh as (_ & _ & S3 & _);
                   eapply rw_cells_transport; [exact NC4| exact MUT| exact WMT| cbn [disjoint_from]; simpl_sizes; lia]) end.
             match type of EL4 with rw_cells _ _ ?X ?cs => assert (EL5 : rw_cells psegs m5 X cs)
               by (unfold hide in STh, RAh, RBh; destruct STh as (_ & _ & S3 & _);
                   eapply rw_cells_transport; [exact EL4| exact MUT| exact WMT| cbn [disjoint_from]; simpl_sizes; lia]) end.
             match type of EXT4 with rw_cells _ _ ?X ?cs => assert (EXT5 : rw_cells psegs m5 X cs)
               by (unfold hide in STh, RAh, RBh; destruct STh as (_ & _ & _ & S4);
                   eapply (rw_cells_transport_n _ _ _ _ _ 4096); [reflexivity| exact EXT4| exact MUT| exact WMT| cbn [disjoint_from]; lia]) end.
             assert (ERR5 : rw_cells psegs m5 (addr! RERRNO) [C4 errv4])
               by (unfold hide in STh, RAh, RBh; destruct STh as (S1 & _ & _ & _);
                   eapply rw_cells_transport; [exact ERR4| exact MUT| exact WMT| cbn [disjoint_from]; simpl_sizes; lia]).
             assert (AUX5 : rauxv_ok m5 ab)
               by (unfold hide in STh, RAh, RBh; destruct STh as (_ & S2 & _ & _);
                   eapply rauxv_ok_frame; [exact AUX4| exact MUT| exact WMT| unfold RAUXV_CELL; cbn [app fst snd];
                   constructor; [cbn [fst snd]; first [ solve [ clear - S2 DSTA; lia ] | lia ]
                                | constructor; [cbn [fst snd]; first [ solve [ clear - RAh RA4 ATL LOSP SPAB; lia ] | lia ]
                                               | constructor; [cbn [fst snd]; first [ solve [ clear - RBh RB4 ATL LOSP SPAB; lia ] | lia ]
                                                              | constructor]]]]).
             clear AR4 NC4 EL4 EXT4 ERR4 AUX4.
             do 18 eexists.
             exists [(Z.to_N (m32 (d_alloc_n d + 1)), (q2, req_fa (2^wbits) 1)); (Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state))],
                    [(q2, A2, req_fa (2^wbits) 1); (q1, A1, req_fa 1 SIZEOF_inflate_state)].
             split; [reflexivity|]. split; [exact FRM4|].
             split; [cbn [zg_tick app]; rewrite ?d_blocks_sd, ?sd_blocks_sd_blocks, ?d_alloc_n_sd; reflexivity|].
             split; [rewrite d_alloc_n_sd; cbn [zg_tick snd]; rewrite (m32_small (d_alloc_n d + 1)) by lia; rewrite m32_small by lia; lia|].
             split; [rewrite d_alloc_n_sd; cbn [zg_tick snd]; rewrite (m32_small (d_alloc_n d + 1)) by lia; rewrite m32_small by lia; intros b [E|[E|[]]]; cbn [fst] in E; subst b; rewrite Z2N.id by lia; lia|].
             split; [rewrite (m32_small (d_alloc_n d + 1)) by lia; constructor; [intros [E|[]]; apply Z2N.inj in E; lia|]; constructor; [intros []| constructor]|].
             split; [cbn; repeat split; reflexivity|].
             split.
             { apply RHEAP_perm with (LB := (q2, A2, req_fa (2^wbits) 1) :: (q1, A1, req_fa 1 SIZEOF_inflate_state) :: LB ++ LBL).
               2: { eapply Permutation.perm_trans; [apply Permutation.perm_skip, Permutation.Permutation_middle|].
                    apply Permutation.Permutation_middle. }
               eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP4| exact MUT| exact WMT|].
               constructor; [apply rclient_write_ok_cons, rclient_write_ok_cons; eapply rclient_range_wok; [| | exact DSTR]; lia|].
               constructor.
               { unfold rclient_write_ok. right; right. exists (q1, A1, req_fa 1 SIZEOF_inflate_state).
                 split; [right; left; reflexivity| cbn; unfold req_fa, SIZEOF_inflate_state; cbn; lia]. }
               constructor; [| constructor]. unfold rclient_write_ok. right; right. exists (q2, A2, req_fa (2^wbits) 1).
               split; [left; reflexivity| cbn; unfold req_fa; lia]. }
             split; [rewrite SO4; exact SO3|].
             split.
             { unfold allocinj_cells. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n sd_blocks zg_tick].
               split; [exact AR5|]. split; [exact NC5|]. split; [exact EL5|]. exists rest4. split; [exact RL4| exact EXT5]. }
             split; [exact MIT|]. split; [exact ST5|]. split; [exact ERR5|]. split; [exact AUX5|].
             split; [unfold Z_OK; lia|].
             split; [reflexivity|].
             split.
             { eapply rpres_trans.
               { eapply (PSpPres.rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo);
                   [exact HP| exact MU| exact WM| constructor; [right; cbn [fst snd]; split; lia| constructor]| exact ATL| lia]. }
               eapply rpres_trans.
               { eapply rpres_weaken; [exact RP3| lia| auto| intros a Ha; right; exact Ha]. }
               eapply rpres_trans; [exact RPm|].
               eapply rpres_trans.
               { eapply rpres_weaken; [exact RP4| lia| intros b Hb; right; exact Hb| intros a Ha; right; exact Ha]. }
               eapply rpres_of_munch'; [exact MUT| exact WMT|].
               intros a Ha HC HX. cbn [outside]. split; [intros Hd; apply HX; left; exact Hd|].
               pose proof (fresh_apart_addr _ _ _ _ _ _ _ _ HP3 HC ltac:(lia)) as FAa.
               pose proof (fresh_apart_addr _ _ _ _ _ _ _ _ HP4 (rclient_addr_cons _ _ _ _ HC) ltac:(lia)) as FBa.
               unfold req_fa, SIZEOF_inflate_state in FAa, FBa. cbn in FAa.
               split; [lia| split; [lia| exact I]]. }
             split; [cbn [LibInvD.inf_blks LibInvD.oblk is_self_blk is_reqwrap is_reqbits is_window_blk iset_window iset_window_blk iset_self_blk iset_reqwrap iset_reqbits map fst];
                     apply Permutation.perm_swap|].
             (* zlib 1.4: the copy's window array: the new block's bytes with the source's first whave over them *)
             split.
             { eexists; eexists; eexists. split; [reflexivity|].
               split; [rewrite arr_len_blit; unfold iarr_u8_of; apply arr_len_init|].
               intros i Hi. rewrite arr_get_blit.
               match goal with |- (if ?c then _ else _) = _ => replace c with true end.
               2:{ symmetry. unfold arr_inb, iarr_u8_of. rewrite arr_len_init, ?HWH.
                   repeat (apply andb_true_intro; split); first [apply Z.leb_le | apply Z.ltb_lt]; lia. }
               f_equal. lia. }
             exists (q1, A1, req_fa 1 SIZEOF_inflate_state), (A1 + 32), (A2 + 32).
             split.
             { cbn [bmap app is_self_blk is_reqwrap is_reqbits iset_window iset_window_blk iset_self_blk iset_reqwrap iset_reqbits]. rewrite (m32_small (d_alloc_n d + 1)) by lia.
               replace ((Z.to_N (d_alloc_n d + 1) =? Z.to_N (d_alloc_n d))%N) with false
                 by (symmetry; apply N.eqb_neq; intros E; apply Z2N.inj in E; lia).
               rewrite N.eqb_refl. reflexivity. }
             split; [unfold HOOK_HDR; reflexivity|].
             split; [right; left; reflexivity|].
             split; [cbn [blk_addr blk_size fst snd]; unfold req_fa, SIZEOF_inflate_state; cbn; lia|].
             split.
             { cbn [is_window_blk iset_window iset_window_blk iset_self_blk iset_reqwrap iset_reqbits]. exists (q2, A2, req_fa (2^wbits) 1).
               split; [cbn [bmap app]; rewrite N.eqb_refl; reflexivity|]. split; [unfold HOOK_HDR; reflexivity|].
               split; [left; reflexivity|]. cbn [blk_addr blk_size fst snd]. unfold req_fa. lia. }
             split; [split; intros; lia|].
             split; [unfold hide in FAh; destruct FAh as (_ & _ & F3 & _); lia|].
             split; [intros _; unfold hide in FBh; destruct FBh as (_ & _ & G3 & _ & G5); split; lia|].
             split; [exact NSC|]. split; [exact DSC|].
             intros _. eexists. split; [exact WCC|].
             rewrite firstn_app, firstn_firstn, Nat.min_id.
             replace (Z.to_nat whave - length (firstn (Z.to_nat whave) wb))%nat with 0%nat
               by (rewrite length_firstn, LWB; first [ solve [ clear - WHV WINH WB15; lia ] | lia ]).
             cbn [firstn]. apply app_nil_r.
  Qed.
  (** copy_P3b:      split of the walk lemma copy_walkP23_proof (              for G10): the proof text at that cut as a
      named lemma; premises = the context entries at the cut, in context order, with their context names (a
      let-bound name is a variable and its equation). Generated by             's                         (copy)
      from a Show dump. *)
  Lemma copy_P3b :
    forall (d : DS)
      (st : PState)
      (LB : list block)
      (LBL : list block)
      (m : mem)
      (ra : word)
      (sp : word)
      (gp : word)
      (tp : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (s0 : word)
      (s1 : word)
      (a2 : word)
      (a3 : word)
      (a4 : word)
      (a5 : word)
      (a6 : word)
      (a7 : word)
      (s2 : word)
      (s3 : word)
      (s4 : word)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (lo : Z)
      (ab : Z)
      (errv : word)
      (s : inflate_state)
      (src : Z)
      (dst : Z)
      (S : Z)
      (win : Z)
      (z0 : list byte)
      (z1 : list byte)
      (dj : list byte)
      (b1 : list byte)
      (b2 : list byte)
      (b2' : list byte)
      (b3 : list byte)
      (b4 : list byte)
      (b5 : list byte)
      (wb : list byte)
      (opq : Z)
      (mode : Z)
      (wbits : Z)
      (whave : Z)
      (lc : Z)
      (dc : Z)
      (nx : Z)
      (HP : RHEAP st (LB ++ LBL) m)
      (LBL0 : DslSpec.LibRepP.lbl_rel (d_blocks d) LBL)
      (m1 : mem)
      (AR : rw_cells psegs m1 AddrP.d_allocinj_armed [C1 (Z_to_bv 8 1)])
      (NC : rw_cells psegs m1 (AddrP.d_allocinj_armed + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))])
      (EL : rw_cells psegs m1 (AddrP.d_allocinj_armed + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))])
      (rest : list byte)
      (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat)
      (EXT : rw_cells psegs m1 AddrP.d_allocinj_ext [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])
      (ERR : rw_cells psegs m1 (addr! (AddrP.d_builtin_tls + 0x24)) [C4 errv])
      (AUX : rauxv_ok m ab)
      (MI : mem_inv psegs m1)
      (ATL : ATOP <= lo)
      (LOSP : lo + 16384 <= bv_unsigned sp)
      (SPAB : bv_unsigned sp <= ab)
      (AB : ab <= 2 ^ 47)
      (SP16 : bv_unsigned sp mod 16 = 0)
      (TP : tp = Z_to_bv 64 RATP)
      (RAE : bv_unsigned ra mod 2 = 0)
      (FRM : frm0 fc)
      (SCH : 0 <= d_sched32 d < 2 ^ 32)
      (AN0 : 0 <= d_alloc_n d)
      (AN1 : d_alloc_n d + 2 < 2 ^ 31)
      (CFG : Forall (fun b : Z => 0 <= b < 256) (d_cfg d))
      (IDS : ids_ok (d_blocks d) (d_alloc_n d))
      (SRC0 : 0 < src)
      (SRCH : src + 112 <= 2 ^ 47)
      (SRC8 : src mod 8 = 0)
      (SRCR : rclient_range (LB ++ LBL) (bv_unsigned sp) src 112)
      (SRCX : no_hookX src 112)
      (S0 : 0 < S)
      (SH47 : S + 7176 <= 2 ^ 47)
      (S8 : S mod 8 = 0)
      (SR : rclient_range (LB ++ LBL) (bv_unsigned sp) S 7176)
      (SX : no_hookX S 7176)
      (MD : 0 <= mode < 2 ^ 31)
      (WBR : 0 <= wbits < 2 ^ 32)
      (NX : codes_lo S <= nx <= codes_lo S + CODE_SIZE * ENOUGH)
      (LCR : 0 <= lc < 2 ^ 64)
      (DCR : 0 <= dc < 2 ^ 64)
      (WIN0 : 0 <= win)
      (DST0 : 0 < dst)
      (DSTH : dst + 112 <= 2 ^ 47)
      (DST8 : dst mod 8 = 0)
      (DSTR : rclient_range (LB ++ LBL) (bv_unsigned sp) dst 112)
      (DSTX : no_libX dst 112)
      (DSTA : dst + 112 <= ab)
      (DJ3 : win <> 0 -> dst + 112 <= win \/ win + 2 ^ wbits <= dst)
      (HMD : is_mode s = mode)
      (HWB : is_wbits s = wbits)
      (HWH : is_whave s = whave)
      (wbk : Prog.blk)
      (HIWB : is_window_blk s = Some wbk)
      (HWIN : win = 0 <-> Some wbk = None)
      (LDh : hide (in_codes S lc <-> in_codes S dc))
      (AL : 140735332483072 <= ATOP)
      (ZSB : 0 <= src /\ src + 112 <= 2 ^ 64)
      (ISB : 0 <= S /\ S + 7176 <= 2 ^ 64)
      (ASPq : ATOP <= bv_unsigned sp)
      (DSB : 0 <= dst /\ dst + 112 <= 2 ^ 64)
      (DISJ : hide ((bv_unsigned sp <= src \/ src + 112 <= ATOP) /\ (bv_unsigned sp <= S \/ S + 7176 <= ATOP) /\ (bv_unsigned sp <= dst \/ dst + 112 <= ATOP) /\ (dst + 112 <= src \/ src + 112 <= dst) /\ (dst + 112 <= S \/ S + 7176 <= dst)))
      (MU : munch [(bv_unsigned sp + -64, bv_unsigned sp)] m m1)
      (WM : wmono psegs m m1)
      (ST : stk psegs m1 lo (bv_unsigned sp + -64))
      (junk : list byte)
      (CHK : 16180 <= mode <= 16211)
      (B0 : 16180 <= mode)
      (B1 : mode <= 16211)
      (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) = bv_unsigned sp - 64)
      (HPR1 : hook_preR d st (LB ++ LBL) m1 errv (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0x84))) (Z_to_bv 64 (bv_unsigned sp + -64)) tp fc lo ab)
      (GB1 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false)
      (WNZ : win <> 0)
      (WB15 : 0 <= wbits <= 23)
      (WINH : win + 2 ^ wbits <= 2 ^ 47)
      (WRANGE : rclient_range (LB ++ LBL) (bv_unsigned sp) win (2 ^ wbits))
      (WNX : no_hookX win (2 ^ wbits))
      (WHV : 0 <= whave <= 2 ^ wbits)
      (PW1 : 0 < 2 ^ wbits)
      (PW2 : 2 ^ wbits <= 2 ^ 23)
      (GB2 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (m32 (d_alloc_n d + 1)) = true)
      (q1 : bptr)
      (pst3 : PState)
      (ms3 : machine_state)
      (HR : evt psegs (fun ms'' : machine_state => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (A : Z), ms'' = MS (mkR (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0x84))) (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0' t1' t2' s0 (Z_to_bv 64 S) (Z_to_bv 64 (A + 32)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 7176) (Z_to_bv 64 src) (Z_to_bv 64 dst) s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0x84)))) fc' None m' (seg_rom psegs) /\ frm0 fc' /\ RHEAP pst3 ((q1, A, req_fa 1 7176) :: LB ++ LBL) m' /\ ps_so pst3 = ps_so st /\ rw_cells psegs m' A [C8 (Z_to_bv 64 (1 * 7176))] /\ (exists body : list byte, rw_cells psegs m' (A + 32) [CB (Z.to_nat (1 * 7176)) body]) /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' (dd_tick d) /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64))) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64))) hook_X m1 m') ms3)
      (t0' : word)
      (t1' : word)
      (t2' : word)
      (a1' : word)
      (a2' : word)
      (a3' : word)
      (a4' : word)
      (a5' : word)
      (a6' : word)
      (a7' : word)
      (t3' : word)
      (t4' : word)
      (t5' : word)
      (t6' : word)
      (FR' : bvmap 5 word)
      (fc' : bv 32)
      (m3 : mem)
      (errv3 : word)
      (A1 : Z)
      (FRM3 : frm0 fc')
      (SO3 : ps_so pst3 = ps_so st)
      (HDR1 : rw_cells psegs m3 A1 [C8 (Z_to_bv 64 (1 * 7176))])
      (RP3 : rpres (LB ++ LBL) (bv_unsigned sp - 64) hook_X m1 m3)
      (RA1 : 0 < A1)
      (RA2 : A1 mod 16 = 0)
      (RA3 : 0 <= 32 + 1 * 7176)
      (RA4 : A1 + (32 + 1 * 7176) <= ATOP)
      (RAh : hide (A1 + (32 + 1 * 7176) <= 65536 \/ AddrP.img_hi <= A1))
      (t0z : word)
      (t1z : word)
      (t2z : word)
      (a1z : word)
      (a2z : word)
      (a3z : word)
      (a4z : word)
      (a5z : word)
      (a6z : word)
      (a7z : word)
      (t3z : word)
      (t4z : word)
      (t5z : word)
      (t6z : word)
      (m3z : mem)
      (MUz : munch [(A1 + 32, A1 + 32 + 7176)] m3 m3z)
      (WMz : wmono psegs m3 m3z)
      (MI3 : mem_inv psegs m3z)
      (body1 : list byte)
      (BODY1 : rw_cells psegs m3z (A1 + 32) [CB (Z.to_nat 7176) body1])
      (RPm : rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m3 m3z)
      (ZS3 : rw_cells psegs m3z src (zs_cells z0 S AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook opq z1))
      (IS3 : rw_cells psegs m3z S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5))
      (DST3 : rw_cells psegs m3z dst [CB 112 dj])
      (FR1 : rw_cells psegs m3z (bv_unsigned sp + -64) [CB 8 (firstn 8 (firstn 16 (firstn 24 (firstn 32 (firstn 40 (firstn 48 (firstn 56 junk))))))); C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])
      (ST3 : stk psegs m3z lo (bv_unsigned sp - 64))
      (HP3 : RHEAP pst3 ((q1, A1, req_fa 1 7176) :: LB ++ LBL) m3z)
      (AEF3 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m3z (dd_tick d))
      (ERR3 : rw_cells psegs m3z RERRNO [C4 errv3])
      (AUX3 : rauxv_ok m3z ab),
    evt psegs (fun ms' : machine_state => implM psegs (liftP (raw_free q1) (sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2))) pst3 (fun (pr : () * DS) (s' : PState) (ms'0 : machine_state) => implM psegs ((modify (fun d0 : DS => sd_blocks d0 (blk_remove (Z.to_N (d_alloc_n d)) (d_blocks d0)));;; ret ()) pr.2) s' (fun (pr0 : () * DS) (s'0 : PState) (ms'1 : machine_state) => implM psegs ((modify (fun d0 : DS => sd_alloc_n d0 (zg_tick {| zg_tick := zg_tick (@None (Prog.blk * (Z -> Z)), {| zg_tick := m32 (m32 (d_alloc_n d + 1) + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZD (m32 (d_alloc_n d + 1)); ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}).2; zg_sched32 := zg_sched32 (@None (Prog.blk * (Z -> Z)), {| zg_tick := m32 (m32 (d_alloc_n d + 1) + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZD (m32 (d_alloc_n d + 1)); ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}).2; zg_cfg := zg_cfg (@None (Prog.blk * (Z -> Z)), {| zg_tick := m32 (m32 (d_alloc_n d + 1) + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZD (m32 (d_alloc_n d + 1)); ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}).2; zg_log := ZF (Z.to_N (d_alloc_n d)) :: zg_log (@None (Prog.blk * (Z -> Z)), {| zg_tick := m32 (m32 (d_alloc_n d + 1) + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZD (m32 (d_alloc_n d + 1)); ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}).2 |}));;; ret (None, Z_MEM_ERROR)) pr0.2) s'0 (fun (r : option inflate_state * Z * DS) (st' : PState) (ms'2 : machine_state) => let '(os, rcv, d') := r in exists (t0'0 t1'0 t2'0 a1 a2'0 a3'0 a4'0 a5'0 a6'0 a7'0 t3'0 t4'0 t5'0 t6'0 : word) (FR'0 : bvmap 5 word) (fc'0 : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), ms'2 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6'0) TEmpty) (Some a5'0) TEmpty) (Some t2'0) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7'0) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0'0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3'0) (TNode TEmpty (Some t4'0) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6'0) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2'0) (TNode TEmpty (Some t3'0) TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 rcv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1'0) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4'0) (TNode TEmpty (Some t5'0) TEmpty))))) FR'0 (ret_pc ra) fc'0 None m' (seg_rom psegs) /\ frm0 fc'0 /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 2 /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb) /\ DslSpec.LibRepP.lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ - (2147483648) <= rcv < 2147483648 /\ match os with | Some s'1 => rcv = Z_OK /\ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' /\ Permutation.Permutation (map fst nb) (inf_blks s'1) /\ (exists (b : N) (ow : option N) (A : arr), s'1 = iset_window (iset_window_blk (iset_self_blk s b) ow) A /\ arr_len A = match ow with | Some _ => 2 ^ wbits | None => arr_len (is_window s) end /\ forall i : Z, 0 <= i < whave -> arr_get A i = arr_get (is_window s) i) /\ exists (blkS : block) (NS W' : Z), DslSpec.LibRepP.bmap (nb ++ d_blocks d) (NL ++ LBL) (is_self_blk s'1) = Some blkS /\ NS = blk_addr blkS + 32 /\ In blkS NL /\ NS + 7176 <= blk_addr blkS + blk_size blkS /\ match is_window_blk s'1 with | Some bw => exists blkW : block, DslSpec.LibRepP.bmap (nb ++ d_blocks d) (NL ++ LBL) bw = Some blkW /\ W' = blk_addr blkW + 32 /\ In blkW NL /\ W' + 2 ^ wbits <= blk_addr blkW + blk_size blkW | None => W' = 0 end /\ (W' = 0 <-> win = 0) /\ (dst + 112 <= NS \/ NS + 7176 <= dst) /\ (W' <> 0 -> (dst + 112 <= W' \/ W' + 2 ^ wbits <= dst) /\ (NS + 7176 <= W' \/ W' + 2 ^ wbits <= NS)) /\ rw_cells psegs m' NS (is_cells dst mode b1 wbits b2 whave b2' W' b3 (rebase S NS lc) (rebase S NS dc) b4 (NS + (nx - S)) b5) /\ rw_cells psegs m' dst (zs_cells z0 NS AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook opq z1) /\ (W' <> 0 -> exists wb' : list byte, rw_cells psegs m' W' [CB (Z.to_nat (2 ^ wbits)) wb'] /\ firstn (Z.to_nat whave) wb' = firstn (Z.to_nat whave) wb) | None => rcv <> Z_OK /\ nb = [] /\ NL = [] /\ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' /\ exists dj' : list byte, rw_cells psegs m' dst [CB 112 dj'] end) ms'1) ms'0) ms') (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0x9c))) (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0z t1z t2z (Z_to_bv 64 (A1 + 32)) (Z_to_bv 64 S) (Z_to_bv 64 (A1 + 32)) a1z a2z a3z a4z a5z a6z a7z (Z_to_bv 64 7176) (Z_to_bv 64 src) (Z_to_bv 64 dst) s5 s6 s7 s8 s9 s10 s11 t3z t4z t5z t6z) FR' (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0x9c))) fc' None m3z (seg_rom psegs)).
  Proof.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH wbk HIWB HWIN LDh AL ZSB ISB ASPq DSB DISJ MU WM ST junk CHK B0 B1 USP HPR1 GB1 WNZ WB15 WINH WRANGE WNX WHV PW1 PW2 GB2 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 errv3 A1 FRM3 SO3 HDR1 RP3 RA1 RA2 RA3 RA4 RAh t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z m3z MUz WMz MI3 body1 BODY1 RPm ZS3 IS3 DST3 FR1 ST3 HP3 AEF3 ERR3 AUX3.
             (* zlib 1.4: ld a0 = S->window ; beqz ; lw a1 = wbits ; li a0,32 ; bgeu (trap) ;
                ld a3 = zalloc ; ld a0 = opaque ; li a2,1 ; sllw a1 ; li a2,1 ; jalr a3 *)
             pose proof IS3 as IS3'. apply is_cells_split in IS3'. destruct IS3' as (_ & _ & _ & IWB3 & _ & _ & _ & IWIN3 & _).
             pose proof ZS3 as ZS3'. apply zs_cells_split in ZS3'. destruct ZS3' as (_ & _ & ZZA3 & ZZF3 & ZOP3 & _).
             zstep. zstep. bf BG2.
             zstep. rewrite (zx32_small wbits) by lia.
             zstep. zstep. zstep. zstep.
             rewrite (sllw_pow23 wbits) by lia. zstep. zstep.
             clear IWB3 IWIN3 ZZA3 ZOP3.
             (* the window's zalloc through the hook: refused (the second tick) *)
             eapply evt_cut.
             { pose proof ZAD as ZAD2. unfold zalloc_hook_denied in ZAD2. eapply ZAD2 with (dd := dd_tick d) (LB := (q1, A1, req_fa 1 7176) :: LB ++ LBL) (lo := lo) (ab := ab) (errv := errv3)
                 (items := 2^wbits) (size := 1); [| lia| lia| unfold HOOK_HDR; lia| exact GB2].
               unfold hook_preR. rewrite USP.
               split; [exact HP3|]. split; [exact AEF3|]. split; [exact ERR3|]. split; [exact AUX3|]. split; [exact MI3|].
               split; [exact ST3|]. split; [exact ATL|]. split; [unfold HOOK_STACK_P; lia|]. split; [lia|]. split; [exact AB|].
               split; [lia|]. split; [exact TP|]. split; [reflexivity|]. split; [exact FRM3|].
               split; [exact SCH|]. split; [unfold dd_tick; rewrite d_alloc_n_sd; rewrite m32_small by lia; lia|].
               split; [unfold dd_tick; rewrite d_alloc_n_sd; rewrite m32_small by lia; lia|]. exact CFG. }
             cbv beta. intros ms5 (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & FR'' & fc''
                                   & m4 & E5 & FRM4 & HP4 & AEF4 & MI4 & ST4 & ERR4 & AUX4 & RP4).
             subst ms5. rewrite USP in RP4, ST4.
             replace (ret_pc (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0xc0)))) with (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0xc0)))
               by (symmetry; apply ret_pc_even; [lia| reflexivity]).
             (* the cells at m4, across the refused hook *)
             assert (ZS4 : rw_cells psegs m4 src (zs_cells z0 S AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook opq z1))
               by (eapply rpres_rw_cells_n; [apply zs_cells_size| exact RP4| exact ZS3
                   | apply rclient_range_cons; eapply rclient_range_mono; [| exact SRCR]; lia| exact SRCX]).
             assert (DST4 : rw_cells psegs m4 dst [CB 112 dj])
               by (eapply rpres_rw_cells_n; [reflexivity| exact RP4| exact DST3
                   | apply rclient_range_cons; eapply rclient_range_mono; [| exact DSTR]; lia
                   | intros a Ha HX; apply (DSTX a Ha); left; exact HX]).
             match type of FR1 with rw_cells _ _ ?A ?cs =>
               assert (FR4 : rw_cells psegs m4 A cs)
                 by (eapply rpres_rw_cells; [exact RP4| exact FR1| left; lia| simpl_sizes; intros a Ha HX; unfold hook_X, PAEF_BLOCK in HX; lia])
             end.
             clear ZS3 IS3 DST3 FR1 BODY1 HDR1 ZZF3.
             pose proof ZS4 as ZS4'. apply zs_cells_split in ZS4'. destruct ZS4' as (_ & _ & _ & ZZF4 & ZOP4 & _).
             (* zlib 1.4: mv s3,a0 ; bnez a0 (not taken) ; ld a2 = zfree ; ld a0 = opaque ; mv a1,s0 ; jalr a2 *)
             zstep. zstep. zstep. bf BG4. zstep. zstep. zstep. zstep.
             clear ZZF4 ZOP4.
             (* the zfree of the state block through the hook: ONE raw_free *)
             apply evt_done.
             eapply implMD_liftP.
             { eapply ZFR with (LB := (q1, A1, req_fa 1 7176) :: LB ++ LBL) (p := q1) (A := A1) (n := req_fa 1 7176) (lo := lo) (ab := ab)
                 (errv := errv3);
                 [exact HP4| left; reflexivity| exact ERR4| exact AUX4| exact MI4| rewrite USP; exact ST4| exact ATL
                 | rewrite USP; unfold HOOK_STACK_P; lia| rewrite USP; lia| exact AB| exact TP]. }
             cbv beta. intros [] pst4 ms6
               (t0''' & t1''' & t2''' & a0''' & a1''' & a2''' & a3''' & a4''' & a5''' & a6''' & a7''' & t3''' & t4''' & t5''' & t6''' & m6
                & E7 & HP6 & SO6 & MI6 & ST6 & ERR6 & AUX6 & RP6).
             subst ms6. rewrite USP in RP6, ST6.
             replace (ret_pc (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0xdc)))) with (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0xdc)))
               by (symmetry; apply ret_pc_even; [lia| reflexivity]).
             pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP4) as ND4.
             change q1 with (blk_id (q1, A1, req_fa 1 7176)) in HP6, RP6.
             rewrite (lb_remove_head' _ _ ND4) in HP6, RP6.
             (* the model: the block leaves the table; then the counter and the result *)
             apply evt_done. apply implM_modify_seq. apply implMD_ret.
             match type of FR4 with rw_cells _ _ ?A ?cs =>
               assert (FR6 : rw_cells psegs m6 A cs)
                 by (eapply rpres_rw_cells; [exact RP6| exact FR4| left; lia| simpl_sizes; intros a Ha []])
             end.
             assert (DST6 : rw_cells psegs m6 dst [CB 112 dj])
               by (eapply rpres_rw_cells_n; [reflexivity| exact RP6| exact DST4
                   | eapply rclient_range_mono; [| exact DSTR]; lia| intros a Ha []]).
             (*          's cells at m6, across the free *)
             match type of AEF4 with allocinj_cells _ _ _ _ ?dd4 =>
               assert (AEF6 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m6 dd4)
             end.
             { destruct AEF4 as (AR4 & NC4 & EL4 & (rest4 & RL4 & EXT4)).
               unfold PAEF_BLOCK, PAEF_EXT in AR4, NC4, EL4, EXT4.
               unfold allocinj_cells, PAEF_BLOCK, PAEF_EXT.
               split; [eapply rpres_rw_cells; [exact RP6| exact AR4| right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia
                                               | intros a Ha []]|].
               split; [eapply rpres_rw_cells; [exact RP6| exact NC4| right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia
                                               | intros a Ha []]|].
               split; [eapply rpres_rw_cells; [exact RP6| exact EL4| right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia
                                               | intros a Ha []]|].
               exists rest4. split; [exact RL4|].
               eapply (rpres_rw_cells_n _ _ _ _ _ _ _ 4096); [reflexivity| exact RP6| exact EXT4
                   | right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia| intros a Ha []]. }
             clear FR4 DST4 AEF4.
             assert (DA : dst + 112 <= bv_unsigned sp - 64 \/ bv_unsigned sp <= dst)
               by (unfold hide in DISJ; destruct DISJ as (_ & _ & DSTB & _); lia).
             (*        (3), the original: + 0xdc: li s0,0 ; mv a0,s4 ; li a2,-4 ; j + 0xf0: the failure tail *)
             zstep. zstep. zstep. zstep.
             eapply copy_fail_tailP with (SP := bv_unsigned sp) (lo := lo) (dj := dj) (rc := -4);
               [exact ST6| exact MI6| lia| lia| exact FR6| exact DST6| lia| lia| exact DA|].
             intros m' dj' MUf WMf MIf STf DSTf.
             rewrite Z_to_bv_bv_unsigned.
             assert (SUBd : sub_fp [(dst + 56, dst + 64)] [(dst, dst + 112)]) by (intros x; cbn [outside fst snd]; lia).
             pose proof (munch_weaken _ _ _ _ SUBd MUf) as MUd.
             destruct (dst_munch_keeps _ _ _ _ _ _ _ (bv_unsigned sp) _ HP6 AEF6 ERR6 AUX6 MUd WMf DSTR ltac:(lia) DSTX ltac:(lia) DSTA)
               as (HPz & AEFz & ERRz & AUXz & RPz).
             apply implM_modify_ret'. apply evt_done.
             (* the POST: nothing granted net, Z_MEM_ERROR *)
             destruct AEFz as (ARz & NCz & ELz & (restz & RLz & EXTz)). unfold dd_tick in *.
             do 18 eexists. exists (@nil (N * (bptr * Z))), (@nil block).
             split; [reflexivity|]. split; [exact FRM4|].
             split; [cbn [zg_tick app]; rewrite ?d_blocks_sd; cbn [blk_remove]; rewrite N.eqb_refl;
                     rewrite ?sd_blocks_sd_blocks, ?d_alloc_n_sd; reflexivity|].
             split; [rewrite d_alloc_n_sd; cbn [zg_tick]; rewrite (m32_small (d_alloc_n d + 1)) by lia; rewrite m32_small by lia; cbn [fst snd zg_tick]; lia|].
             split; [intros b []|]. split; [constructor|].
             split; [exact I|].
             split; [cbn [app]; exact HPz|].
             split; [rewrite SO6; exact SO3|].
             split.
             { unfold allocinj_cells. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n sd_blocks zg_tick].
               split; [exact ARz|]. split; [exact NCz|]. split; [exact ELz|]. exists restz. split; [exact RLz| exact EXTz]. }
             split; [exact MIf|]. split; [exact STf|]. split; [exact ERRz|]. split; [exact AUXz|].
             split; [unfold Z_MEM_ERROR; lia|].
             split; [unfold Z_MEM_ERROR, Z_OK; lia|]. split; [reflexivity|]. split; [reflexivity|].
             split; [| exists dj'; exact DSTf].
             eapply rpres_trans.
             { eapply (PSpPres.rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo);
                 [exact HP| exact MU| exact WM| constructor; [right; cbn [fst snd]; split; lia| constructor]| exact ATL| lia]. }
             eapply rpres_trans.
             { eapply rpres_weaken; [exact RP3| lia| auto| intros a Ha; right; exact Ha]. }
             eapply rpres_trans; [exact RPm|].
             eapply rpres_trans.
             { eapply rpres_weaken; [exact RP4| lia| intros b Hb; right; exact Hb| intros a Ha; right; exact Ha]. }
             eapply rpres_trans; [| exact RPz].
             eapply rpres_weaken; [exact RP6| lia| auto| intros a []].
  Qed.
  (** copy_P4_tail:      split of the walk lemma copy_walkP23_proof (              for G10): the proof text at that cut as a
      named lemma; premises = the context entries at the cut, in context order, with their context names (a
      let-bound name is a variable and its equation). Generated by             's                         (copy)
      from a Show dump. *)
  Lemma copy_P4_tail :
    forall (d : DS)
      (st : PState)
      (LB : list block)
      (LBL : list block)
      (m : mem)
      (ra : word)
      (sp : word)
      (gp : word)
      (tp : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (s0 : word)
      (s1 : word)
      (a2 : word)
      (a3 : word)
      (a4 : word)
      (a5 : word)
      (a6 : word)
      (a7 : word)
      (s2 : word)
      (s3 : word)
      (s4 : word)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (lo : Z)
      (ab : Z)
      (errv : word)
      (s : inflate_state)
      (src : Z)
      (dst : Z)
      (S : Z)
      (win : Z)
      (z0 : list byte)
      (z1 : list byte)
      (dj : list byte)
      (b1 : list byte)
      (b2 : list byte)
      (b2' : list byte)
      (b3 : list byte)
      (b4 : list byte)
      (b5 : list byte)
      (wb : list byte)
      (opq : Z)
      (mode : Z)
      (wbits : Z)
      (whave : Z)
      (lc : Z)
      (dc : Z)
      (nx : Z)
      (HP : RHEAP st (LB ++ LBL) m)
      (LBL0 : DslSpec.LibRepP.lbl_rel (d_blocks d) LBL)
      (m1 : mem)
      (AR : rw_cells psegs m1 AddrP.d_allocinj_armed [C1 (Z_to_bv 8 1)])
      (NC : rw_cells psegs m1 (AddrP.d_allocinj_armed + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))])
      (EL : rw_cells psegs m1 (AddrP.d_allocinj_armed + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))])
      (rest : list byte)
      (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat)
      (EXT : rw_cells psegs m1 AddrP.d_allocinj_ext [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])
      (ERR : rw_cells psegs m1 (addr! (AddrP.d_builtin_tls + 0x24)) [C4 errv])
      (AUX : rauxv_ok m ab)
      (MI : mem_inv psegs m1)
      (ATL : ATOP <= lo)
      (LOSP : lo + 16384 <= bv_unsigned sp)
      (SPAB : bv_unsigned sp <= ab)
      (AB : ab <= 2 ^ 47)
      (SP16 : bv_unsigned sp mod 16 = 0)
      (TP : tp = Z_to_bv 64 RATP)
      (RAE : bv_unsigned ra mod 2 = 0)
      (FRM : frm0 fc)
      (SCH : 0 <= d_sched32 d < 2 ^ 32)
      (AN0 : 0 <= d_alloc_n d)
      (AN1 : d_alloc_n d + 2 < 2 ^ 31)
      (CFG : Forall (fun b : Z => 0 <= b < 256) (d_cfg d))
      (IDS : ids_ok (d_blocks d) (d_alloc_n d))
      (SRC0 : 0 < src)
      (SRCH : src + 112 <= 2 ^ 47)
      (SRC8 : src mod 8 = 0)
      (SRCR : rclient_range (LB ++ LBL) (bv_unsigned sp) src 112)
      (SRCX : no_hookX src 112)
      (S0 : 0 < S)
      (SH47 : S + 7176 <= 2 ^ 47)
      (S8 : S mod 8 = 0)
      (SR : rclient_range (LB ++ LBL) (bv_unsigned sp) S 7176)
      (SX : no_hookX S 7176)
      (MD : 0 <= mode < 2 ^ 31)
      (WBR : 0 <= wbits < 2 ^ 32)
      (NX : codes_lo S <= nx <= codes_lo S + CODE_SIZE * ENOUGH)
      (LCR : 0 <= lc < 2 ^ 64)
      (DCR : 0 <= dc < 2 ^ 64)
      (WIN0 : 0 <= win)
      (DST0 : 0 < dst)
      (DSTH : dst + 112 <= 2 ^ 47)
      (DST8 : dst mod 8 = 0)
      (DSTR : rclient_range (LB ++ LBL) (bv_unsigned sp) dst 112)
      (DSTX : no_libX dst 112)
      (DSTA : dst + 112 <= ab)
      (DJ3 : win <> 0 -> dst + 112 <= win \/ win + 2 ^ wbits <= dst)
      (HMD : is_mode s = mode)
      (HWB : is_wbits s = wbits)
      (HWH : is_whave s = whave)
      (wbk : Prog.blk)
      (HIWB : is_window_blk s = Some wbk)
      (HWIN : win = 0 <-> Some wbk = None)
      (LDh : hide (in_codes S lc <-> in_codes S dc))
      (AL : 140735332483072 <= ATOP)
      (ZSB : 0 <= src /\ src + 112 <= 2 ^ 64)
      (ISB : 0 <= S /\ S + 7176 <= 2 ^ 64)
      (ASPq : ATOP <= bv_unsigned sp)
      (DSB : 0 <= dst /\ dst + 112 <= 2 ^ 64)
      (DISJ : hide ((bv_unsigned sp <= src \/ src + 112 <= ATOP) /\ (bv_unsigned sp <= S \/ S + 7176 <= ATOP) /\ (bv_unsigned sp <= dst \/ dst + 112 <= ATOP) /\ (dst + 112 <= src \/ src + 112 <= dst) /\ (dst + 112 <= S \/ S + 7176 <= dst)))
      (MU : munch [(bv_unsigned sp + -64, bv_unsigned sp)] m m1)
      (WM : wmono psegs m m1)
      (ST : stk psegs m1 lo (bv_unsigned sp + -64))
      (junk : list byte)
      (CHK : 16180 <= mode <= 16211)
      (B0 : 16180 <= mode)
      (B1 : mode <= 16211)
      (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) = bv_unsigned sp - 64)
      (HPR1 : hook_preR d st (LB ++ LBL) m1 errv (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0x84))) (Z_to_bv 64 (bv_unsigned sp + -64)) tp fc lo ab)
      (GB1 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false)
      (WNZ : win <> 0)
      (WB15 : 0 <= wbits <= 23)
      (WINH : win + 2 ^ wbits <= 2 ^ 47)
      (WRANGE : rclient_range (LB ++ LBL) (bv_unsigned sp) win (2 ^ wbits))
      (WNX : no_hookX win (2 ^ wbits))
      (WHV : 0 <= whave <= 2 ^ wbits)
      (PW1 : 0 < 2 ^ wbits)
      (PW2 : 2 ^ wbits <= 2 ^ 23)
      (GB2 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (m32 (d_alloc_n d + 1)) = false)
      (q1 : bptr)
      (pst3 : PState)
      (ms3 : machine_state)
      (HR : evt psegs (fun ms'' : machine_state => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (A : Z), ms'' = MS (mkR (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0x84))) (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0' t1' t2' s0 (Z_to_bv 64 S) (Z_to_bv 64 (A + 32)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 7176) (Z_to_bv 64 src) (Z_to_bv 64 dst) s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0x84)))) fc' None m' (seg_rom psegs) /\ frm0 fc' /\ RHEAP pst3 ((q1, A, req_fa 1 7176) :: LB ++ LBL) m' /\ ps_so pst3 = ps_so st /\ rw_cells psegs m' A [C8 (Z_to_bv 64 (1 * 7176))] /\ (exists body : list byte, rw_cells psegs m' (A + 32) [CB (Z.to_nat (1 * 7176)) body]) /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' (dd_tick d) /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64))) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64))) hook_X m1 m') ms3)
      (t0' : word)
      (t1' : word)
      (t2' : word)
      (a1' : word)
      (a2' : word)
      (a3' : word)
      (a4' : word)
      (a5' : word)
      (a6' : word)
      (a7' : word)
      (t3' : word)
      (t4' : word)
      (t5' : word)
      (t6' : word)
      (FR' : bvmap 5 word)
      (fc' : bv 32)
      (m3 : mem)
      (errv3 : word)
      (A1 : Z)
      (FRM3 : frm0 fc')
      (SO3 : ps_so pst3 = ps_so st)
      (HDR1 : rw_cells psegs m3 A1 [C8 (Z_to_bv 64 (1 * 7176))])
      (RP3 : rpres (LB ++ LBL) (bv_unsigned sp - 64) hook_X m1 m3)
      (RA1 : 0 < A1)
      (RA2 : A1 mod 16 = 0)
      (RA3 : 0 <= 32 + 1 * 7176)
      (RA4 : A1 + (32 + 1 * 7176) <= ATOP)
      (RAh : hide (A1 + (32 + 1 * 7176) <= 65536 \/ AddrP.img_hi <= A1))
      (t0z : word)
      (t1z : word)
      (t2z : word)
      (a1z : word)
      (a2z : word)
      (a3z : word)
      (a4z : word)
      (a5z : word)
      (a6z : word)
      (a7z : word)
      (t3z : word)
      (t4z : word)
      (t5z : word)
      (t6z : word)
      (m3z : mem)
      (MUz : munch [(A1 + 32, A1 + 32 + 7176)] m3 m3z)
      (WMz : wmono psegs m3 m3z)
      (MI3 : mem_inv psegs m3z)
      (body1 : list byte)
      (RPm : rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m3 m3z)
      (ST3 : stk psegs m3z lo (bv_unsigned sp - 64))
      (HP3 : RHEAP pst3 ((q1, A1, req_fa 1 7176) :: LB ++ LBL) m3z)
      (AEF3 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m3z (dd_tick d))
      (ERR3 : rw_cells psegs m3z RERRNO [C4 errv3])
      (AUX3 : rauxv_ok m3z ab)
      (q2 : bptr)
      (pst4 : PState)
      (ms5 : machine_state)
      (HR2 : evt psegs (fun ms'' : machine_state => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (A : Z), ms'' = MS (mkR (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0xc0))) (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0' t1' t2' (Z_to_bv 64 (A1 + 32)) (Z_to_bv 64 S) (Z_to_bv 64 (A + 32)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 7176) (Z_to_bv 64 src) (Z_to_bv 64 dst) s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0xc0)))) fc' None m' (seg_rom psegs) /\ frm0 fc' /\ RHEAP pst4 ((q2, A, req_fa (2 ^ wbits) 1) :: (q1, A1, req_fa 1 7176) :: LB ++ LBL) m' /\ ps_so pst4 = ps_so pst3 /\ rw_cells psegs m' A [C8 (Z_to_bv 64 (2 ^ wbits * 1))] /\ (exists body : list byte, rw_cells psegs m' (A + 32) [CB (Z.to_nat (2 ^ wbits * 1)) body]) /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' (dd_tick (dd_tick d)) /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64))) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ rpres ((q1, A1, req_fa 1 7176) :: LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64))) hook_X m3z m') ms5)
      (t0'' : word)
      (t1'' : word)
      (t2'' : word)
      (a1'' : word)
      (a2'' : word)
      (a3'' : word)
      (a4'' : word)
      (a5'' : word)
      (a6'' : word)
      (a7'' : word)
      (t3'' : word)
      (t4'' : word)
      (t5'' : word)
      (t6'' : word)
      (FR'' : bvmap 5 word)
      (fc'' : bv 32)
      (m4 : mem)
      (errv4 : word)
      (A2 : Z)
      (FRM4 : frm0 fc'')
      (HP4 : RHEAP pst4 ((q2, A2, req_fa (2 ^ wbits) 1) :: (q1, A1, req_fa 1 7176) :: LB ++ LBL) m4)
      (SO4 : ps_so pst4 = ps_so pst3)
      (HDR2 : rw_cells psegs m4 A2 [C8 (Z_to_bv 64 (2 ^ wbits * 1))])
      (body2 : list byte)
      (BODY2 : rw_cells psegs m4 (A2 + 32) [CB (Z.to_nat (2 ^ wbits * 1)) body2])
      (AEF4 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m4 (dd_tick (dd_tick d)))
      (MI4 : mem_inv psegs m4)
      (ST4 : stk psegs m4 lo (bv_unsigned sp - 64))
      (ERR4 : rw_cells psegs m4 RERRNO [C4 errv4])
      (AUX4 : rauxv_ok m4 ab)
      (RP4 : rpres ((q1, A1, req_fa 1 7176) :: LB ++ LBL) (bv_unsigned sp - 64) hook_X m3z m4)
      (RB1 : 0 < A2)
      (RB2 : A2 mod 16 = 0)
      (RB3 : 0 <= 32 + 2 ^ wbits * 1)
      (RB4 : A2 + (32 + 2 ^ wbits * 1) <= ATOP)
      (RBh : hide (A2 + (32 + 2 ^ wbits * 1) <= 65536 \/ AddrP.img_hi <= A2))
      (ZS4 : rw_cells psegs m4 src (zs_cells z0 S AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook opq z1))
      (IS4 : rw_cells psegs m4 S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5))
      (DST4 : rw_cells psegs m4 dst [CB 112 dj])
      (WC4 : hide (rw_cells psegs m4 win [CB (Z.to_nat (2 ^ wbits)) wb]))
      (NSB4 : hide (rw_cells psegs m4 (A1 + 32) [CB (Z.to_nat (1 * 7176)) body1]))
      (FR4 : rw_cells psegs m4 (bv_unsigned sp + -64) [CB 8 (firstn 8 (firstn 16 (firstn 24 (firstn 32 (firstn 40 (firstn 48 (firstn 56 junk))))))); C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])
      (FAh : hide ((A1 + (32 + 1 * 7176) <= src \/ src + 112 <= A1) /\ (A1 + (32 + 1 * 7176) <= S \/ S + 7176 <= A1) /\ (A1 + (32 + 1 * 7176) <= dst \/ dst + 112 <= A1) /\ (A1 + (32 + 1 * 7176) <= win \/ win + 2 ^ wbits <= A1)))
      (FBh : hide ((A2 + (32 + 2 ^ wbits * 1) <= src \/ src + 112 <= A2) /\ (A2 + (32 + 2 ^ wbits * 1) <= S \/ S + 7176 <= A2) /\ (A2 + (32 + 2 ^ wbits * 1) <= dst \/ dst + 112 <= A2) /\ (A2 + (32 + 2 ^ wbits * 1) <= win \/ win + 2 ^ wbits <= A2) /\ (A2 + (32 + 2 ^ wbits * 1) <= A1 \/ A1 + (32 + 1 * 7176) <= A2)))
      (LWB : length wb = Z.to_nat (2 ^ wbits)),
    evt psegs (fun ms' : machine_state => implM psegs ((modify (fun d0 : DS => sd_alloc_n d0 (zg_tick (Some (Z.to_N (m32 (d_alloc_n d + 1)), G0 (m32 (d_alloc_n d + 1))), {| zg_tick := m32 (m32 (d_alloc_n d + 1) + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (m32 (d_alloc_n d + 1))) (req_fa (2 ^ wbits) 1); ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}).2));;; ret (Some (iset_window (iset_window_blk (iset_self_blk s (Z.to_N (d_alloc_n d))) (Some (Z.to_N (m32 (d_alloc_n d + 1))))) (arr_blit (iarr_u8_of (G0 (m32 (d_alloc_n d + 1))) 0 (2 ^ wbits)) 0 (is_window s) 0 (is_whave s))), Z_OK)) ((), sd_blocks (Some q2, sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2)).2 ((Z.to_N (m32 (d_alloc_n d + 1)), (q2, req_fa (2 ^ wbits) 1)) :: d_blocks (Some q2, sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2)).2)).2) pst4 (fun (r : option inflate_state * Z * DS) (st' : PState) (ms'0 : machine_state) => let '(os, rcv, d') := r in exists (t0'0 t1'0 t2'0 a1 a2'0 a3'0 a4'0 a5'0 a6'0 a7'0 t3'0 t4'0 t5'0 t6'0 : word) (FR'0 : bvmap 5 word) (fc'0 : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), ms'0 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6'0) TEmpty) (Some a5'0) TEmpty) (Some t2'0) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7'0) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0'0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3'0) (TNode TEmpty (Some t4'0) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6'0) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2'0) (TNode TEmpty (Some t3'0) TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 rcv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1'0) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4'0) (TNode TEmpty (Some t5'0) TEmpty))))) FR'0 (ret_pc ra) fc'0 None m' (seg_rom psegs) /\ frm0 fc'0 /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 2 /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb) /\ DslSpec.LibRepP.lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ - (2147483648) <= rcv < 2147483648 /\ match os with | Some s' => rcv = Z_OK /\ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' /\ Permutation.Permutation (map fst nb) (inf_blks s') /\ (exists (b : N) (ow : option N) (A : arr), s' = iset_window (iset_window_blk (iset_self_blk s b) ow) A /\ arr_len A = match ow with | Some _ => 2 ^ wbits | None => arr_len (is_window s) end /\ forall i : Z, 0 <= i < whave -> arr_get A i = arr_get (is_window s) i) /\ exists (blkS : block) (NS W' : Z), DslSpec.LibRepP.bmap (nb ++ d_blocks d) (NL ++ LBL) (is_self_blk s') = Some blkS /\ NS = blk_addr blkS + 32 /\ In blkS NL /\ NS + 7176 <= blk_addr blkS + blk_size blkS /\ match is_window_blk s' with | Some bw => exists blkW : block, DslSpec.LibRepP.bmap (nb ++ d_blocks d) (NL ++ LBL) bw = Some blkW /\ W' = blk_addr blkW + 32 /\ In blkW NL /\ W' + 2 ^ wbits <= blk_addr blkW + blk_size blkW | None => W' = 0 end /\ (W' = 0 <-> win = 0) /\ (dst + 112 <= NS \/ NS + 7176 <= dst) /\ (W' <> 0 -> (dst + 112 <= W' \/ W' + 2 ^ wbits <= dst) /\ (NS + 7176 <= W' \/ W' + 2 ^ wbits <= NS)) /\ rw_cells psegs m' NS (is_cells dst mode b1 wbits b2 whave b2' W' b3 (rebase S NS lc) (rebase S NS dc) b4 (NS + (nx - S)) b5) /\ rw_cells psegs m' dst (zs_cells z0 NS AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook opq z1) /\ (W' <> 0 -> exists wb' : list byte, rw_cells psegs m' W' [CB (Z.to_nat (2 ^ wbits)) wb'] /\ firstn (Z.to_nat whave) wb' = firstn (Z.to_nat whave) wb) | None => rcv <> Z_OK /\ nb = [] /\ NL = [] /\ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' /\ exists dj' : list byte, rw_cells psegs m' dst [CB 112 dj'] end) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6'') TEmpty) (Some a5'') TEmpty) (Some t2'') (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some (Z_to_bv 64 src)) TEmpty) (Some (Z_to_bv 64 src)) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0xc0)))) (TNode (TNode (TNode TEmpty (Some a7'') TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some s9) TEmpty)) (Some t0'') (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3'') (TNode TEmpty (Some t4'') TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6'') TEmpty) (Some (Z_to_bv 64 (A1 + 32))) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some (Z_to_bv 64 dst)) TEmpty) (Some a2'') (TNode TEmpty (Some t3'') TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -64))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 (A2 + 32))) TEmpty) (Some (Z_to_bv 64 (A2 + 32))) (TNode TEmpty (Some s10) TEmpty)) (Some t1'') (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4'') (TNode TEmpty (Some t5'') TEmpty))))) FR'' (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0x138))) fc'' None m4 (seg_rom psegs)).
  Proof.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH wbk HIWB HWIN LDh AL ZSB ISB ASPq DSB DISJ MU WM ST junk CHK B0 B1 USP HPR1 GB1 WNZ WB15 WINH WRANGE WNX WHV PW1 PW2 GB2 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 errv3 A1 FRM3 SO3 HDR1 RP3 RA1 RA2 RA3 RA4 RAh t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z m3z MUz WMz MI3 body1 RPm ST3 HP3 AEF3 ERR3 AUX3 q2 pst4 ms5 HR2 t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' FR'' fc'' m4 errv4 A2 FRM4 HP4 SO4 HDR2 body2 BODY2 AEF4 MI4 ST4 ERR4 AUX4 RP4 RB1 RB2 RB3 RB4 RBh ZS4 IS4 DST4 WC4 NSB4 FR4 FAh FBh LWB.
             eapply copy_tailP with (W := A2 + 32) (win := win) (wbits := wbits) (whave := whave) (mode := mode) (lc := lc) (dc := dc)
               (nx := nx) (za := AddrP.f_fa_zalloc_hook) (zf := AddrP.f_fa_zfree_hook) (opq := opq) (z0 := z0) (z1 := z1) (dj := dj)
               (b1 := b1) (b2 := b2) (b2' := b2') (b3 := b3) (b4 := b4) (b5 := b5) (body := body1) (wb := wb) (wbody := body2).
             1: lia. 1: lia. 1: lia. 1: lia. 1: lia. 1: lia. 1: lia. 1: lia. 1: lia. 1: lia. 1: lia.   (*      one sentence per premise (3.2 s u as one) *)
             1: (unfold codes_lo, CODE_SIZE, ENOUGH, ENOUGH_LENS, ENOUGH_DISTS, IS_CODES in NX; cbn in NX; lia). 1: lia. 1: lia.
             1: (split; intros; lia). 1: lia. 1: lia. 1: (intros _; split; [lia| split; [lia| split; lia]]).
             1: (unfold hide in DISJ; destruct DISJ as (_ & _ & _ & D1 & _); lia).
             1: (unfold hide in DISJ; destruct DISJ as (_ & _ & _ & _ & D2); lia).
             1: (unfold hide in FAh; destruct FAh as (_ & _ & F3 & _); lia).
             1: (unfold hide in FAh; destruct FAh as (F1 & _ & _ & _); lia).
             1: (unfold hide in FAh; destruct FAh as (_ & F2 & _ & _); lia).
             1: (intros _; unfold hide in FAh, FBh; destruct FAh as (_ & _ & _ & F4); destruct FBh as (_ & G2 & G3 & G4 & G5);
                 destruct (DJ3 WNZ) as [D3|D3]; (split; [lia| split; [lia| split; [lia| split; [lia| split; lia]]]])).
             1: exact ZS4. 1: exact IS4. 1: exact DST4. 1: (unfold hide in NSB4; exact NSB4).
             1: (intros _; unfold hide in WC4; split; [exact WC4| rewrite Z.mul_1_r in BODY2; exact BODY2]). 1: exact MI4.
             intros ra5 t05 t15 t25 a25 a35 a45 a55 a65 a75 t35 t45 t55 t65 m5 MUT WMT MIT NSC DSC WCC.
             (*        (1): the issued law of the copy's distcode is patch 02's under the premise *)
             rewrite (issued_eq_02 S _ lc dc LDh) in NSC.
             unfold WALL, wlen in MUT. rewrite (proj2 (Z.eqb_neq (A2 + 32) 0)) in MUT by lia.
             specialize (WCC ltac:(lia)).
             clear ZS4 IS4 DST4 NSB4 WC4 BODY2 HDR2.
             (* the frame and the stack across the tail *)
             match type of FR4 with rw_cells _ _ ?A ?cs =>
               assert (FR5 : rw_cells psegs m5 A cs)
                 by (unfold hide in DISJ; destruct DISJ as (_ & _ & DB & _ & _);
                     eapply rw_cells_transport; [exact FR4| exact MUT| exact WMT| cbn [disjoint_from]; simpl_sizes; lia])
             end.
             assert (ST5 : stk psegs m5 lo (bv_unsigned sp - 64))
               by (unfold hide in DISJ; destruct DISJ as (_ & _ & DB & _ & _);
                   eapply stk_transport_disjoint; [exact ST4| exact MUT| exact WMT| cbn [disjoint_from]; lia]).
             clear FR4 ST4.
             (*        (2), the original (from + 0xf4): the epilogue: seven loads, release, add sp, mv a0,a2 (+ 0x114), ret *)
             zstep.
             zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR5 ST5 (bv_unsigned sp). zstep. zstep. zstep.
             apply evt_done.
             apply implM_modify_ret'. apply evt_done.
        exact (copy_P4_post d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH wbk HIWB HWIN LDh AL ZSB ISB ASPq DSB DISJ MU WM ST junk CHK B0 B1 USP HPR1 GB1 WNZ WB15 WINH WRANGE WNX WHV PW1 PW2 GB2 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 errv3 A1 FRM3 SO3 HDR1 RP3 RA1 RA2 RA3 RA4 RAh t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z m3z MUz WMz MI3 body1 RPm ST3 HP3 AEF3 ERR3 AUX3 q2 pst4 ms5 HR2 t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' FR'' fc'' m4 errv4 A2 FRM4 HP4 SO4 body2 AEF4 MI4 ERR4 AUX4 RP4 RB1 RB2 RB3 RB4 RBh FAh FBh LWB ra5 t05 t15 t25 a25 a35 a45 a55 a65 a75 t35 t45 t55 t65 m5 MUT WMT MIT NSC DSC WCC ST5).
  Qed.
  (** copy_P2_tail:      split of the walk lemma copy_walkP23_proof (              for G10): the proof text at that cut as a
      named lemma; premises = the context entries at the cut, in context order, with their context names (a
      let-bound name is a variable and its equation). Generated by             's                         (copy)
      from a Show dump. *)
  Lemma copy_P2_tail :
    forall (d : DS)
      (st : PState)
      (LB : list block)
      (LBL : list block)
      (m : mem)
      (ra : word)
      (sp : word)
      (gp : word)
      (tp : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (s0 : word)
      (s1 : word)
      (a2 : word)
      (a3 : word)
      (a4 : word)
      (a5 : word)
      (a6 : word)
      (a7 : word)
      (s2 : word)
      (s3 : word)
      (s4 : word)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (lo : Z)
      (ab : Z)
      (errv : word)
      (s : inflate_state)
      (src : Z)
      (dst : Z)
      (S : Z)
      (z0 : list byte)
      (z1 : list byte)
      (dj : list byte)
      (b1 : list byte)
      (b2 : list byte)
      (b2' : list byte)
      (b3 : list byte)
      (b4 : list byte)
      (b5 : list byte)
      (wb : list byte)
      (opq : Z)
      (mode : Z)
      (wbits : Z)
      (whave : Z)
      (lc : Z)
      (dc : Z)
      (nx : Z)
      (HP : RHEAP st (LB ++ LBL) m)
      (LBL0 : DslSpec.LibRepP.lbl_rel (d_blocks d) LBL)
      (m1 : mem)
      (AR : rw_cells psegs m1 AddrP.d_allocinj_armed [C1 (Z_to_bv 8 1)])
      (NC : rw_cells psegs m1 (AddrP.d_allocinj_armed + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))])
      (EL : rw_cells psegs m1 (AddrP.d_allocinj_armed + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))])
      (rest : list byte)
      (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat)
      (EXT : rw_cells psegs m1 AddrP.d_allocinj_ext [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])
      (ERR : rw_cells psegs m1 (addr! (AddrP.d_builtin_tls + 0x24)) [C4 errv])
      (AUX : rauxv_ok m ab)
      (MI : mem_inv psegs m1)
      (ATL : ATOP <= lo)
      (LOSP : lo + 16384 <= bv_unsigned sp)
      (SPAB : bv_unsigned sp <= ab)
      (AB : ab <= 2 ^ 47)
      (SP16 : bv_unsigned sp mod 16 = 0)
      (TP : tp = Z_to_bv 64 RATP)
      (RAE : bv_unsigned ra mod 2 = 0)
      (FRM : frm0 fc)
      (SCH : 0 <= d_sched32 d < 2 ^ 32)
      (AN0 : 0 <= d_alloc_n d)
      (AN1 : d_alloc_n d + 2 < 2 ^ 31)
      (CFG : Forall (fun b : Z => 0 <= b < 256) (d_cfg d))
      (IDS : ids_ok (d_blocks d) (d_alloc_n d))
      (SRC0 : 0 < src)
      (SRCH : src + 112 <= 2 ^ 47)
      (SRC8 : src mod 8 = 0)
      (SRCR : rclient_range (LB ++ LBL) (bv_unsigned sp) src 112)
      (SRCX : no_hookX src 112)
      (S0 : 0 < S)
      (SH47 : S + 7176 <= 2 ^ 47)
      (S8 : S mod 8 = 0)
      (SR : rclient_range (LB ++ LBL) (bv_unsigned sp) S 7176)
      (SX : no_hookX S 7176)
      (MD : 0 <= mode < 2 ^ 31)
      (WBR : 0 <= wbits < 2 ^ 32)
      (NX : codes_lo S <= nx <= codes_lo S + CODE_SIZE * ENOUGH)
      (LCR : 0 <= lc < 2 ^ 64)
      (DCR : 0 <= dc < 2 ^ 64)
      (WINP : 0 <> 0 -> 0 <= wbits <= 23 /\ 0 + 2 ^ wbits <= 2 ^ 47 /\ rw_cells psegs m 0 [CB (Z.to_nat (2 ^ wbits)) wb] /\ rclient_range (LB ++ LBL) (bv_unsigned sp) 0 (2 ^ wbits) /\ no_hookX 0 (2 ^ wbits) /\ 0 <= whave <= 2 ^ wbits)
      (WIN0 : 0 <= 0)
      (DST0 : 0 < dst)
      (DSTH : dst + 112 <= 2 ^ 47)
      (DST8 : dst mod 8 = 0)
      (DSTR : rclient_range (LB ++ LBL) (bv_unsigned sp) dst 112)
      (DSTX : no_libX dst 112)
      (DSTA : dst + 112 <= ab)
      (DJ3 : 0 <> 0 -> dst + 112 <= 0 \/ 0 + 2 ^ wbits <= dst)
      (HMD : is_mode s = mode)
      (HWB : is_wbits s = wbits)
      (HWH : is_whave s = whave)
      (HIWB : is_window_blk s = None)
      (HWIN : 0 = 0 <-> @None Prog.blk = None)
      (LDh : hide (in_codes S lc <-> in_codes S dc))
      (AL : 140735332483072 <= ATOP)
      (ZSB : 0 <= src /\ src + 112 <= 2 ^ 64)
      (ISB : 0 <= S /\ S + 7176 <= 2 ^ 64)
      (ASPq : ATOP <= bv_unsigned sp)
      (DSB : 0 <= dst /\ dst + 112 <= 2 ^ 64)
      (DISJ : hide ((bv_unsigned sp <= src \/ src + 112 <= ATOP) /\ (bv_unsigned sp <= S \/ S + 7176 <= ATOP) /\ (bv_unsigned sp <= dst \/ dst + 112 <= ATOP) /\ (dst + 112 <= src \/ src + 112 <= dst) /\ (dst + 112 <= S \/ S + 7176 <= dst)))
      (MU : munch [(bv_unsigned sp + -64, bv_unsigned sp)] m m1)
      (WM : wmono psegs m m1)
      (ST : stk psegs m1 lo (bv_unsigned sp + -64))
      (junk : list byte)
      (CHK : 16180 <= mode <= 16211)
      (B0 : 16180 <= mode)
      (B1 : mode <= 16211)
      (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) = bv_unsigned sp - 64)
      (HPR1 : hook_preR d st (LB ++ LBL) m1 errv (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0x84))) (Z_to_bv 64 (bv_unsigned sp + -64)) tp fc lo ab)
      (GB1 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false)
      (q1 : bptr)
      (pst3 : PState)
      (ms3 : machine_state)
      (HR : evt psegs (fun ms'' : machine_state => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (A : Z), ms'' = MS (mkR (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0x84))) (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0' t1' t2' s0 (Z_to_bv 64 S) (Z_to_bv 64 (A + 32)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 7176) (Z_to_bv 64 src) (Z_to_bv 64 dst) s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0x84)))) fc' None m' (seg_rom psegs) /\ frm0 fc' /\ RHEAP pst3 ((q1, A, req_fa 1 7176) :: LB ++ LBL) m' /\ ps_so pst3 = ps_so st /\ rw_cells psegs m' A [C8 (Z_to_bv 64 (1 * 7176))] /\ (exists body : list byte, rw_cells psegs m' (A + 32) [CB (Z.to_nat (1 * 7176)) body]) /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' (dd_tick d) /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64))) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64))) hook_X m1 m') ms3)
      (t0' : word)
      (t1' : word)
      (t2' : word)
      (a1' : word)
      (a2' : word)
      (a3' : word)
      (a4' : word)
      (a5' : word)
      (a6' : word)
      (a7' : word)
      (t3' : word)
      (t4' : word)
      (t5' : word)
      (t6' : word)
      (FR' : bvmap 5 word)
      (fc' : bv 32)
      (m3 : mem)
      (errv3 : word)
      (A1 : Z)
      (FRM3 : frm0 fc')
      (SO3 : ps_so pst3 = ps_so st)
      (HDR1 : rw_cells psegs m3 A1 [C8 (Z_to_bv 64 (1 * 7176))])
      (RP3 : rpres (LB ++ LBL) (bv_unsigned sp - 64) hook_X m1 m3)
      (RA1 : 0 < A1)
      (RA2 : A1 mod 16 = 0)
      (RA3 : 0 <= 32 + 1 * 7176)
      (RA4 : A1 + (32 + 1 * 7176) <= ATOP)
      (RAh : hide (A1 + (32 + 1 * 7176) <= 65536 \/ AddrP.img_hi <= A1))
      (FAh : hide ((A1 + (32 + 1 * 7176) <= src \/ src + 112 <= A1) /\ (A1 + (32 + 1 * 7176) <= S \/ S + 7176 <= A1) /\ (A1 + (32 + 1 * 7176) <= dst \/ dst + 112 <= A1)))
      (t0z : word)
      (t1z : word)
      (t2z : word)
      (a1z : word)
      (a2z : word)
      (a3z : word)
      (a4z : word)
      (a5z : word)
      (a6z : word)
      (a7z : word)
      (t3z : word)
      (t4z : word)
      (t5z : word)
      (t6z : word)
      (m3z : mem)
      (MUz : munch [(A1 + 32, A1 + 32 + 7176)] m3 m3z)
      (WMz : wmono psegs m3 m3z)
      (MI3 : mem_inv psegs m3z)
      (body1 : list byte)
      (BODY1 : rw_cells psegs m3z (A1 + 32) [CB (Z.to_nat 7176) body1])
      (RPm : rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m3 m3z)
      (ZS3 : rw_cells psegs m3z src (zs_cells z0 S AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook opq z1))
      (IS3 : rw_cells psegs m3z S (is_cells src mode b1 wbits b2 whave b2' 0 b3 lc dc b4 nx b5))
      (DST3 : rw_cells psegs m3z dst [CB 112 dj])
      (FR1 : rw_cells psegs m3z (bv_unsigned sp + -64) [CB 8 (firstn 8 (firstn 16 (firstn 24 (firstn 32 (firstn 40 (firstn 48 (firstn 56 junk))))))); C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])
      (ST3 : stk psegs m3z lo (bv_unsigned sp - 64))
      (HP3 : RHEAP pst3 ((q1, A1, req_fa 1 7176) :: LB ++ LBL) m3z)
      (AEF3 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m3z (dd_tick d))
      (ERR3 : rw_cells psegs m3z RERRNO [C4 errv3])
      (AUX3 : rauxv_ok m3z ab),
    evt psegs (fun ms' : machine_state => implM psegs (match (Some q1, d).1 with | Some p => modify (fun d0 : DS => sd_blocks d0 ((Z.to_N (d_alloc_n d), (p, req_fa 1 SIZEOF_inflate_state)) :: d_blocks d0));;; ret () | None => unrD end (Some q1, d).2) pst3 (fun (pr : () * DS) (s' : PState) (ms'0 : machine_state) => implM psegs ((modify (fun d0 : DS => sd_alloc_n d0 (m32 (d_alloc_n d + 1)));;; ret (Some (iset_self_blk s (Z.to_N (d_alloc_n d))), Z_OK)) pr.2) s' (fun (r : option inflate_state * Z * DS) (st' : PState) (ms'1 : machine_state) => let '(os, rcv, d') := r in exists (t0'0 t1'0 t2'0 a1 a2'0 a3'0 a4'0 a5'0 a6'0 a7'0 t3'0 t4'0 t5'0 t6'0 : word) (FR'0 : bvmap 5 word) (fc'0 : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), ms'1 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6'0) TEmpty) (Some a5'0) TEmpty) (Some t2'0) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7'0) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0'0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3'0) (TNode TEmpty (Some t4'0) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6'0) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2'0) (TNode TEmpty (Some t3'0) TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 rcv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1'0) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4'0) (TNode TEmpty (Some t5'0) TEmpty))))) FR'0 (ret_pc ra) fc'0 None m' (seg_rom psegs) /\ frm0 fc'0 /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 2 /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb) /\ DslSpec.LibRepP.lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ - (2147483648) <= rcv < 2147483648 /\ match os with | Some s'0 => rcv = Z_OK /\ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' /\ Permutation.Permutation (map fst nb) (inf_blks s'0) /\ (exists (b : N) (ow : option N) (A : arr), s'0 = iset_window (iset_window_blk (iset_self_blk s b) ow) A /\ arr_len A = match ow with | Some _ => 2 ^ wbits | None => arr_len (is_window s) end /\ forall i : Z, 0 <= i < whave -> arr_get A i = arr_get (is_window s) i) /\ exists (blkS : block) (NS W' : Z), DslSpec.LibRepP.bmap (nb ++ d_blocks d) (NL ++ LBL) (is_self_blk s'0) = Some blkS /\ NS = blk_addr blkS + 32 /\ In blkS NL /\ NS + 7176 <= blk_addr blkS + blk_size blkS /\ match is_window_blk s'0 with | Some bw => exists blkW : block, DslSpec.LibRepP.bmap (nb ++ d_blocks d) (NL ++ LBL) bw = Some blkW /\ W' = blk_addr blkW + 32 /\ In blkW NL /\ W' + 2 ^ wbits <= blk_addr blkW + blk_size blkW | None => W' = 0 end /\ (W' = 0 <-> 0 = 0) /\ (dst + 112 <= NS \/ NS + 7176 <= dst) /\ (W' <> 0 -> (dst + 112 <= W' \/ W' + 2 ^ wbits <= dst) /\ (NS + 7176 <= W' \/ W' + 2 ^ wbits <= NS)) /\ rw_cells psegs m' NS (is_cells dst mode b1 wbits b2 whave b2' W' b3 (rebase S NS lc) (rebase S NS dc) b4 (NS + (nx - S)) b5) /\ rw_cells psegs m' dst (zs_cells z0 NS AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook opq z1) /\ (W' <> 0 -> exists wb' : list byte, rw_cells psegs m' W' [CB (Z.to_nat (2 ^ wbits)) wb'] /\ firstn (Z.to_nat whave) wb' = firstn (Z.to_nat whave) wb) | None => rcv <> Z_OK /\ nb = [] /\ NL = [] /\ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' /\ exists dj' : list byte, rw_cells psegs m' dst [CB 112 dj'] end) ms'0) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6z) TEmpty) (Some a5z) TEmpty) (Some t2z) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some (Z_to_bv 64 src)) TEmpty) (Some (Z_to_bv 64 src)) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0x9c)))) (TNode (TNode (TNode TEmpty (Some a7z) TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some s9) TEmpty)) (Some t0z) (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3z) (TNode TEmpty (Some t4z) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6z) TEmpty) (Some (Z_to_bv 64 (A1 + 32))) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some (Z_to_bv 64 dst)) TEmpty) (Some a2z) (TNode TEmpty (Some t3z) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -64))) (TNode (TNode (TNode TEmpty (Some z64) TEmpty) (Some z64) (TNode TEmpty (Some s10) TEmpty)) (Some t1z) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4z) (TNode TEmpty (Some t5z) TEmpty))))) FR' (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0x138))) fc' None m3z (seg_rom psegs)).
  Proof.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WINP WIN0 DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH HIWB HWIN LDh AL ZSB ISB ASPq DSB DISJ MU WM ST junk CHK B0 B1 USP HPR1 GB1 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 errv3 A1 FRM3 SO3 HDR1 RP3 RA1 RA2 RA3 RA4 RAh FAh t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z m3z MUz WMz MI3 body1 BODY1 RPm ZS3 IS3 DST3 FR1 ST3 HP3 AEF3 ERR3 AUX3.
          eapply copy_tailP with (W := 0) (win := 0) (wbits := wbits) (whave := whave) (mode := mode) (lc := lc) (dc := dc) (nx := nx)
            (za := AddrP.f_fa_zalloc_hook) (zf := AddrP.f_fa_zfree_hook) (opq := opq) (z0 := z0) (z1 := z1) (dj := dj)
            (b1 := b1) (b2 := b2) (b2' := b2') (b3 := b3) (b4 := b4) (b5 := b5) (body := body1) (wb := wb) (wbody := @nil byte);
            [lia| lia| lia| lia| lia| lia| lia| lia| lia| lia| lia
            | unfold codes_lo, CODE_SIZE, ENOUGH, ENOUGH_LENS, ENOUGH_DISTS, IS_CODES in NX; cbn in NX; lia| lia| lia
            | tauto| lia| lia| intros H; exfalso; apply H; reflexivity
            | unfold hide in DISJ; destruct DISJ as (_ & _ & _ & D1 & _); lia
            | unfold hide in DISJ; destruct DISJ as (_ & _ & _ & _ & D2); lia
            | unfold hide in FAh; destruct FAh as (_ & _ & F3); lia
            | unfold hide in FAh; destruct FAh as (F1 & _ & _); lia
            | unfold hide in FAh; destruct FAh as (_ & F2 & _); lia
            | intros H; exfalso; apply H; reflexivity
            | exact ZS3| exact IS3| exact DST3| exact BODY1| intros H; exfalso; apply H; reflexivity| exact MI3|].
          intros ra5 t05 t15 t25 a25 a35 a45 a55 a65 a75 t35 t45 t55 t65 m5 MUT WMT MIT NSC DSC _.
          (*        (1): the issued law of the copy's distcode is patch 02's under the premise *)
          rewrite (issued_eq_02 S _ lc dc LDh) in NSC.
          unfold WALL, wlen in MUT. cbn [Z.eqb] in MUT.
          match type of MUT with munch _ ?ma ?mb =>
            assert (MUT' : munch [(dst, dst + 112); (A1 + 32, A1 + 32 + 7176)] ma mb)
              by (eapply munch_weaken; [| exact MUT]; subfp)
          end.
          clear MUT ZS3 IS3 DST3 BODY1 HDR1.
          (* the frame and the stack across the tail *)
          match type of FR1 with rw_cells _ _ ?A ?cs =>
            assert (FR5 : rw_cells psegs m5 A cs)
              by (unfold hide in DISJ; destruct DISJ as (_ & _ & DB & _ & _);
                  eapply rw_cells_transport; [exact FR1| exact MUT'| exact WMT| cbn [disjoint_from]; simpl_sizes; lia])
          end.
          assert (ST5 : stk psegs m5 lo (bv_unsigned sp - 64))
            by (unfold hide in DISJ; destruct DISJ as (_ & _ & DB & _ & _);
                eapply stk_transport_disjoint; [exact ST3| exact MUT'| exact WMT| cbn [disjoint_from]; lia]).
          clear FR1 ST3.
          (*        (2), the original (from + 0xf4): the epilogue: seven loads, release, add sp, mv a0,a2 (+ 0x114), ret *)
          zstep.
          zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR5 ST5 (bv_unsigned sp). zstep. zstep. zstep.
          apply evt_done.
          (* the model: the replay's grant, then the counter, then the result *)
          apply implM_modify_seq. apply implMD_ret. apply evt_done.
          apply implM_modify_ret'. apply evt_done.
          (* the POST: what the tail left, carried to the end *)
          pose proof (rclient_range_statics _ _ _ _ _ _ HP DSTR ltac:(lia) ltac:(lia)) as (DE & DA).
          assert (DA1 : dst + 112 <= PAEF_BLOCK \/ PAEF_BLOCK + 24 <= dst)
            by (apply apart_of_pointwise; [lia| lia| intros a Ha Hb; apply (DSTX a Ha); right; left; exact Hb]).
          assert (DA2 : dst + 112 <= PAEF_EXT \/ PAEF_EXT + 4096 <= dst)
            by (apply apart_of_pointwise; [lia| lia| intros a Ha Hb; apply (DSTX a Ha); right; right; exact Hb]).
          assert (STh : hide ((dst + 112 <= RERRNO \/ RERRNO + 4 <= dst) /\ (dst + 112 <= RAUXV_CELL \/ RAUXV_CELL + 8 <= dst)
                              /\ (dst + 112 <= PAEF_BLOCK \/ PAEF_BLOCK + 24 <= dst) /\ (dst + 112 <= PAEF_EXT \/ PAEF_EXT + 4096 <= dst)))
            by (unfold hide; exact (conj DE (conj DA (conj DA1 DA2)))).
          clear DE DA DA1 DA2.
          destruct AEF3 as (AR3 & NC3 & EL3 & (rest3 & RL3 & EXT3)). unfold dd_tick in *.
          unfold PAEF_BLOCK, PAEF_EXT in AR3, NC3, EL3, EXT3, STh. unfold RERRNO in ERR3, STh. unfold RAUXV_CELL in STh.
          assert (AR5 : rw_cells psegs m5 (addr! PAEF_BLOCK) [C1 (Z_to_bv 8 1)])
            by (unfold hide in STh, RAh; destruct STh as (_ & _ & S3 & _);
                eapply rw_cells_transport; [exact AR3| exact MUT'| exact WMT| cbn [disjoint_from]; simpl_sizes; lia]).
          match type of NC3 with rw_cells _ _ ?X ?cs => assert (NC5 : rw_cells psegs m5 X cs)
            by (unfold hide in STh, RAh; destruct STh as (_ & _ & S3 & _);
                eapply rw_cells_transport; [exact NC3| exact MUT'| exact WMT| cbn [disjoint_from]; simpl_sizes; lia]) end.
          match type of EL3 with rw_cells _ _ ?X ?cs => assert (EL5 : rw_cells psegs m5 X cs)
            by (unfold hide in STh, RAh; destruct STh as (_ & _ & S3 & _);
                eapply rw_cells_transport; [exact EL3| exact MUT'| exact WMT| cbn [disjoint_from]; simpl_sizes; lia]) end.
          match type of EXT3 with rw_cells _ _ ?X ?cs => assert (EXT5 : rw_cells psegs m5 X cs)
            by (unfold hide in STh, RAh; destruct STh as (_ & _ & _ & S4);
                eapply (rw_cells_transport_n _ _ _ _ _ 4096); [reflexivity| exact EXT3| exact MUT'| exact WMT| cbn [disjoint_from]; lia]) end.
          assert (ERR5 : rw_cells psegs m5 (addr! RERRNO) [C4 errv3])
            by (unfold hide in STh, RAh; destruct STh as (S1 & _ & _ & _);
                eapply rw_cells_transport; [exact ERR3| exact MUT'| exact WMT| cbn [disjoint_from]; simpl_sizes; lia]).
          assert (AUX5 : rauxv_ok m5 ab)
            by (unfold hide in STh, RAh; destruct STh as (_ & S2 & _ & _);
                eapply rauxv_ok_frame; [exact AUX3| exact MUT'| exact WMT| unfold RAUXV_CELL; cbn [app fst snd];
                constructor; [cbn [fst snd]; lia| constructor; [cbn [fst snd]; lia| constructor]]]).
          clear AR3 NC3 EL3 EXT3 ERR3 AUX3.
          do 18 eexists. exists [(Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state))], [(q1, A1, req_fa 1 SIZEOF_inflate_state)].
          split; [reflexivity|]. split; [exact FRM3|].
          split; [cbn [zg_tick app]; rewrite d_alloc_n_sd; reflexivity|].
          split; [rewrite d_alloc_n_sd; cbn [zg_tick]; rewrite m32_small by lia; lia|].
          split; [intros b [E|[]]; cbn [fst] in E; subst b; rewrite d_alloc_n_sd; cbn [zg_tick]; rewrite m32_small by lia;
                  rewrite Z2N.id by lia; lia|].
          split; [constructor; [intros []| constructor]|].
          split; [cbn; split; [reflexivity| split; [reflexivity| exact I]]|].
          split.
          { apply RHEAP_perm with (LB := (q1, A1, req_fa 1 SIZEOF_inflate_state) :: LB ++ LBL); [| apply Permutation.Permutation_middle].
            eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP3| exact MUT'| exact WMT|].
            constructor; [apply rclient_write_ok_cons; eapply rclient_range_wok; [| | exact DSTR]; lia|].
            constructor; [| constructor]. unfold rclient_write_ok. right; right. exists (q1, A1, req_fa 1 SIZEOF_inflate_state).
            split; [left; reflexivity| cbn; unfold req_fa, SIZEOF_inflate_state; cbn; lia]. }
          split; [exact SO3|].
          split.
          { unfold allocinj_cells. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n sd_blocks zg_tick].
            split; [exact AR5|]. split; [exact NC5|]. split; [exact EL5|]. exists rest3. split; [exact RL3| exact EXT5]. }
          split; [exact MIT|]. split; [exact ST5|]. split; [exact ERR5|]. split; [exact AUX5|].
          split; [unfold Z_OK; lia|].
          split; [reflexivity|].
          split.
          { eapply rpres_trans.
            { eapply (PSpPres.rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo);
                [exact HP| exact MU| exact WM| constructor; [right; cbn [fst snd]; split; lia| constructor]| exact ATL| lia]. }
            eapply rpres_trans.
            { eapply rpres_weaken; [exact RP3| lia| auto| intros a Ha; right; exact Ha]. }
            eapply rpres_trans; [exact RPm|].
            eapply rpres_of_munch'; [exact MUT'| exact WMT|].
            intros a Ha HC HX. cbn [outside]. split; [intros Hd; apply HX; left; exact Hd|].
            split; [| exact I].
            pose proof (fresh_apart_addr _ _ _ _ _ _ _ _ HP3 HC ltac:(lia)) as FAa. unfold req_fa, SIZEOF_inflate_state in FAa. cbn in FAa. lia. }
          split; [apply perm_self_none; exact HIWB|].
          split; [exists (Z.to_N (d_alloc_n d)), None, (is_window s);
                  split; [apply iset_window_none14; exact HIWB| split; [reflexivity| intros i Hi; reflexivity]]|].
          exists (q1, A1, req_fa 1 SIZEOF_inflate_state), (A1 + 32), 0.
          split; [cbn [bmap app is_self_blk is_reqwrap is_reqbits iset_self_blk iset_reqwrap iset_reqbits]; rewrite N.eqb_refl; reflexivity|].
          split; [unfold HOOK_HDR; reflexivity|].
          split; [left; reflexivity|].
          split; [cbn [blk_addr blk_size fst snd]; unfold req_fa, SIZEOF_inflate_state; cbn; lia|].
          split; [cbn [is_window_blk iset_self_blk iset_reqwrap iset_reqbits]; rewrite HIWB; reflexivity|].
          split; [tauto|].
          split; [unfold hide in FAh; destruct FAh as (_ & _ & F3); lia|].
          split; [intros H; exfalso; apply H; reflexivity|].
          split; [exact NSC|]. split; [exact DSC|].
          intros H; exfalso; apply H; reflexivity.
  Qed.
  (** copy_P3:      split of the walk lemma copy_walkP23_proof (              for G10): the proof text at that cut as a
      named lemma; premises = the context entries at the cut, in context order, with their context names (a
      let-bound name is a variable and its equation). Generated by             's                         (copy)
      from a Show dump. *)
  Lemma copy_P3 :
    forall (d : DS)
      (st : PState)
      (LB : list block)
      (LBL : list block)
      (m : mem)
      (ra : word)
      (sp : word)
      (gp : word)
      (tp : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (s0 : word)
      (s1 : word)
      (a2 : word)
      (a3 : word)
      (a4 : word)
      (a5 : word)
      (a6 : word)
      (a7 : word)
      (s2 : word)
      (s3 : word)
      (s4 : word)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (lo : Z)
      (ab : Z)
      (errv : word)
      (s : inflate_state)
      (src : Z)
      (dst : Z)
      (S : Z)
      (win : Z)
      (z0 : list byte)
      (z1 : list byte)
      (dj : list byte)
      (b1 : list byte)
      (b2 : list byte)
      (b2' : list byte)
      (b3 : list byte)
      (b4 : list byte)
      (b5 : list byte)
      (wb : list byte)
      (opq : Z)
      (mode : Z)
      (wbits : Z)
      (whave : Z)
      (lc : Z)
      (dc : Z)
      (nx : Z)
      (HP : RHEAP st (LB ++ LBL) m)
      (LBL0 : DslSpec.LibRepP.lbl_rel (d_blocks d) LBL)
      (m1 : mem)
      (AR : rw_cells psegs m1 AddrP.d_allocinj_armed [C1 (Z_to_bv 8 1)])
      (NC : rw_cells psegs m1 (AddrP.d_allocinj_armed + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))])
      (EL : rw_cells psegs m1 (AddrP.d_allocinj_armed + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))])
      (rest : list byte)
      (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat)
      (EXT : rw_cells psegs m1 AddrP.d_allocinj_ext [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])
      (ERR : rw_cells psegs m1 (addr! (AddrP.d_builtin_tls + 0x24)) [C4 errv])
      (AUX : rauxv_ok m ab)
      (MI : mem_inv psegs m1)
      (ATL : ATOP <= lo)
      (LOSP : lo + 16384 <= bv_unsigned sp)
      (SPAB : bv_unsigned sp <= ab)
      (AB : ab <= 2 ^ 47)
      (SP16 : bv_unsigned sp mod 16 = 0)
      (TP : tp = Z_to_bv 64 RATP)
      (RAE : bv_unsigned ra mod 2 = 0)
      (FRM : frm0 fc)
      (SCH : 0 <= d_sched32 d < 2 ^ 32)
      (AN0 : 0 <= d_alloc_n d)
      (AN1 : d_alloc_n d + 2 < 2 ^ 31)
      (CFG : Forall (fun b : Z => 0 <= b < 256) (d_cfg d))
      (IDS : ids_ok (d_blocks d) (d_alloc_n d))
      (SRC0 : 0 < src)
      (SRCH : src + 112 <= 2 ^ 47)
      (SRC8 : src mod 8 = 0)
      (SRCR : rclient_range (LB ++ LBL) (bv_unsigned sp) src 112)
      (SRCX : no_hookX src 112)
      (S0 : 0 < S)
      (SH47 : S + 7176 <= 2 ^ 47)
      (S8 : S mod 8 = 0)
      (SR : rclient_range (LB ++ LBL) (bv_unsigned sp) S 7176)
      (SX : no_hookX S 7176)
      (MD : 0 <= mode < 2 ^ 31)
      (WBR : 0 <= wbits < 2 ^ 32)
      (NX : codes_lo S <= nx <= codes_lo S + CODE_SIZE * ENOUGH)
      (LCR : 0 <= lc < 2 ^ 64)
      (DCR : 0 <= dc < 2 ^ 64)
      (WIN0 : 0 <= win)
      (DST0 : 0 < dst)
      (DSTH : dst + 112 <= 2 ^ 47)
      (DST8 : dst mod 8 = 0)
      (DSTR : rclient_range (LB ++ LBL) (bv_unsigned sp) dst 112)
      (DSTX : no_libX dst 112)
      (DSTA : dst + 112 <= ab)
      (DJ3 : win <> 0 -> dst + 112 <= win \/ win + 2 ^ wbits <= dst)
      (HMD : is_mode s = mode)
      (HWB : is_wbits s = wbits)
      (HWH : is_whave s = whave)
      (wbk : Prog.blk)
      (HIWB : is_window_blk s = Some wbk)
      (HWIN : win = 0 <-> Some wbk = None)
      (LDh : hide (in_codes S lc <-> in_codes S dc))
      (AL : 140735332483072 <= ATOP)
      (ZSB : 0 <= src /\ src + 112 <= 2 ^ 64)
      (ISB : 0 <= S /\ S + 7176 <= 2 ^ 64)
      (ASPq : ATOP <= bv_unsigned sp)
      (DSB : 0 <= dst /\ dst + 112 <= 2 ^ 64)
      (DISJ : hide ((bv_unsigned sp <= src \/ src + 112 <= ATOP) /\ (bv_unsigned sp <= S \/ S + 7176 <= ATOP) /\ (bv_unsigned sp <= dst \/ dst + 112 <= ATOP) /\ (dst + 112 <= src \/ src + 112 <= dst) /\ (dst + 112 <= S \/ S + 7176 <= dst)))
      (ZSh : hide (rw_cells psegs m src (zs_cells z0 S AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook opq z1)))
      (ISh : hide (rw_cells psegs m S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5)))
      (DSTh : hide (rw_cells psegs m dst [CB 112 dj]))
      (MU : munch [(bv_unsigned sp + -64, bv_unsigned sp)] m m1)
      (WM : wmono psegs m m1)
      (ST : stk psegs m1 lo (bv_unsigned sp + -64))
      (junk : list byte)
      (FR0 : rw_cells psegs m1 (bv_unsigned sp + -64) [CB 8 (firstn 8 (firstn 16 (firstn 24 (firstn 32 (firstn 40 (firstn 48 (firstn 56 junk))))))); C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])
      (ZS : rw_cells psegs m1 src (zs_cells z0 S AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook opq z1))
      (IS : rw_cells psegs m1 S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5))
      (DST : rw_cells psegs m1 dst [CB 112 dj])
      (Z0 : rw_cells psegs m1 src [CB 56 z0])
      (ZST : rw_cells psegs m1 (src + 56) [C8 (Z_to_bv 64 S)])
      (ZZA : rw_cells psegs m1 (src + 64) [C8 (Z_to_bv 64 AddrP.f_fa_zalloc_hook)])
      (ZZF : rw_cells psegs m1 (src + 72) [C8 (Z_to_bv 64 AddrP.f_fa_zfree_hook)])
      (ZOP : rw_cells psegs m1 (src + 80) [C8 (Z_to_bv 64 opq)])
      (Z1 : rw_cells psegs m1 (src + 88) [CB 24 z1])
      (ISTRM : rw_cells psegs m1 S [C8 (Z_to_bv 64 src)])
      (IMODE : rw_cells psegs m1 (S + 8) [C4 (Z_to_bv 64 mode)])
      (IB1 : rw_cells psegs m1 (S + 12) [CB 56 b1])
      (IWB : rw_cells psegs m1 (S + 68) [C4 (Z_to_bv 64 wbits)])
      (IB2 : rw_cells psegs m1 (S + 72) [CB 4 b2])
      (IWH : rw_cells psegs m1 (S + 76) [C4 (Z_to_bv 64 whave)])
      (IB2' : rw_cells psegs m1 (S + 80) [CB 8 b2'])
      (IWIN : rw_cells psegs m1 (S + 88) [C8 (Z_to_bv 64 win)])
      (IB3 : rw_cells psegs m1 (S + 96) [CB 24 b3])
      (ILC : rw_cells psegs m1 (S + 120) [C8 (Z_to_bv 64 lc)])
      (IDC : rw_cells psegs m1 (S + 128) [C8 (Z_to_bv 64 dc)])
      (IB4 : rw_cells psegs m1 (S + 136) [CB 24 b4])
      (INX : rw_cells psegs m1 (S + 160) [C8 (Z_to_bv 64 nx)])
      (CHK : 16180 <= mode <= 16211)
      (B0 : 16180 <= mode)
      (B1 : mode <= 16211)
      (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) = bv_unsigned sp - 64)
      (HPR1 : hook_preR d st (LB ++ LBL) m1 errv (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0x84))) (Z_to_bv 64 (bv_unsigned sp + -64)) tp fc lo ab)
      (GB1 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false)
      (WNZ : win <> 0)
      (WB15 : 0 <= wbits <= 23)
      (WINH : win + 2 ^ wbits <= 2 ^ 47)
      (WRANGE : rclient_range (LB ++ LBL) (bv_unsigned sp) win (2 ^ wbits))
      (WNX : no_hookX win (2 ^ wbits))
      (WHV : 0 <= whave <= 2 ^ wbits)
      (PW1 : 0 < 2 ^ wbits)
      (PW2 : 2 ^ wbits <= 2 ^ 23)
      (WC1 : hide (rw_cells psegs m1 win [CB (Z.to_nat (2 ^ wbits)) wb]))
      (GB2 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (m32 (d_alloc_n d + 1)) = true),
    evt psegs (fun ms' : machine_state => implM psegs (match Prog.mbind (Prog.MRet (None, {| zg_tick := m32 (m32 (d_alloc_n d + 1) + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZD (m32 (d_alloc_n d + 1)); ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |})) (fun p : option (Prog.blk * (Z -> Z)) * zghost => match p.1 with | Some (wb0, g) => ZIface.sret (Some (iset_window (iset_window_blk (iset_self_blk s (Z.to_N (d_alloc_n d))) (Some wb0)) (arr_blit (iarr_u8_of g 0 (2 ^ wbits)) 0 (is_window s) 0 (is_whave s))), Z_OK) | None => fun s12 : zghost => ZIface.sret (None, Z_MEM_ERROR) {| zg_tick := zg_tick s12; zg_sched32 := zg_sched32 s12; zg_cfg := zg_cfg s12; zg_log := ZF (Z.to_N (d_alloc_n d)) :: zg_log s12 |} end p.2) with | Prog.MRet (a, g) => replayD raw_malloc raw_free (rev (zg_log g));;; modify (fun d0 : DS => sd_alloc_n d0 (zg_tick g));;; ret a | _ => unrD end d) st (fun (r : option inflate_state * Z * DS) (st' : PState) (ms'0 : machine_state) => let '(os, rcv, d') := r in exists (t0' t1' t2' a1 a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), ms'0 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6') TEmpty) (Some a5') TEmpty) (Some t2') (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7') TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0') (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3') (TNode TEmpty (Some t4') TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6') TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2') (TNode TEmpty (Some t3') TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 rcv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1') (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4') (TNode TEmpty (Some t5') TEmpty))))) FR' (ret_pc ra) fc' None m' (seg_rom psegs) /\ frm0 fc' /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 2 /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb) /\ DslSpec.LibRepP.lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ - (2147483648) <= rcv < 2147483648 /\ match os with | Some s' => rcv = Z_OK /\ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' /\ Permutation.Permutation (map fst nb) (inf_blks s') /\ (exists (b : N) (ow : option N) (A : arr), s' = iset_window (iset_window_blk (iset_self_blk s b) ow) A /\ arr_len A = match ow with | Some _ => 2 ^ wbits | None => arr_len (is_window s) end /\ forall i : Z, 0 <= i < whave -> arr_get A i = arr_get (is_window s) i) /\ exists (blkS : block) (NS W' : Z), DslSpec.LibRepP.bmap (nb ++ d_blocks d) (NL ++ LBL) (is_self_blk s') = Some blkS /\ NS = blk_addr blkS + HOOK_HDR /\ In blkS NL /\ NS + 7176 <= blk_addr blkS + blk_size blkS /\ match is_window_blk s' with | Some bw => exists blkW : block, DslSpec.LibRepP.bmap (nb ++ d_blocks d) (NL ++ LBL) bw = Some blkW /\ W' = blk_addr blkW + HOOK_HDR /\ In blkW NL /\ W' + 2 ^ wbits <= blk_addr blkW + blk_size blkW | None => W' = 0 end /\ (W' = 0 <-> win = 0) /\ (dst + 112 <= NS \/ NS + 7176 <= dst) /\ (W' <> 0 -> (dst + 112 <= W' \/ W' + 2 ^ wbits <= dst) /\ (NS + 7176 <= W' \/ W' + 2 ^ wbits <= NS)) /\ rw_cells psegs m' NS (is_cells dst mode b1 wbits b2 whave b2' W' b3 (rebase S NS lc) (rebase S NS dc) b4 (NS + (nx - S)) b5) /\ rw_cells psegs m' dst (zs_cells z0 NS AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook opq z1) /\ (W' <> 0 -> exists wb' : list byte, rw_cells psegs m' W' [CB (Z.to_nat (2 ^ wbits)) wb'] /\ firstn (Z.to_nat whave) wb' = firstn (Z.to_nat whave) wb) | None => rcv <> Z_OK /\ nb = [] /\ NL = [] /\ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' /\ exists dj' : list byte, rw_cells psegs m' dst [CB 112 dj'] end) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some (Z_to_bv 64 31)) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some (Z_to_bv 64 src)) TEmpty) (Some (Z_to_bv 64 1)) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0x84)))) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 AddrP.f_fa_zalloc_hook)) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some (Z_to_bv 64 dst)) TEmpty) (Some (Z_to_bv 64 7176)) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -64))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 7176)) TEmpty) (Some (Z_to_bv 64 opq)) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 (mode - 16180))) (TNode TEmpty (Some t5) TEmpty))))) FR (Z_to_bv 64 AddrP.f_fa_zalloc_hook) fc None m1 (seg_rom psegs)).
  Proof.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH wbk HIWB HWIN LDh AL ZSB ISB ASPq DSB DISJ ZSh ISh DSTh MU WM ST junk FR0 ZS IS DST Z0 ZST ZZA ZZF ZOP Z1 ISTRM IMODE IB1 IWB IB2 IWH IB2' IWIN IB3 ILC IDC IB4 INX CHK B0 B1 USP HPR1 GB1 WNZ WB15 WINH WRANGE WNX WHV PW1 PW2 WC1 GB2.
             cbn [ZIface.sret rev app zg_log zg_tick replayD].
             apply evt_done. apply implMD_bind_cps. apply implMD_bind_cps.
             eapply implMD_liftP.
             { eapply ZAG with (dd := d) (LB := LB ++ LBL) (lo := lo) (ab := ab) (errv := errv) (items := 1) (size := 7176);
                 [exact HPR1| lia| lia| unfold HOOK_HDR; lia| exact GB1]. }
             cbv beta. intros r pst3 ms3 HR. destruct r as [q1|]; [| apply evt_done; apply implMD_unr].
             eapply evt_cut; [exact HR|]. cbv beta.
             intros ms4 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m3 & errv3 & A1
                         & E4 & FRM3 & HP3 & SO3 & HDR1 & (body1 & BODY1) & AEF3 & MI3 & ST3 & ERR3 & AUX3 & RP3).
             subst ms4. rewrite USP in RP3, ST3.
             replace (ret_pc (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0x84)))) with (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0x84)))
               by (symmetry; apply ret_pc_even; [lia| reflexivity]).
             pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q1, A1, req_fa 1 7176) HP3 (or_introl eq_refl)) as RG1.
             unfold rblock_range, req_fa in RG1. cbn [blk_addr blk_size fst snd] in RG1. destruct RG1 as (RA1 & RA2 & RA3 & RA4 & RA5).
             assert (RAh : hide (A1 + (32 + 1 * 7176) <= AddrP.img_lo \/ AddrP.img_hi <= A1)) by exact RA5. clear RA5.
             unfold HOOK_HDR in *.
             assert (ZS3 : rw_cells psegs m3 src (zs_cells z0 S AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook opq z1))
               by (eapply rpres_rw_cells_n; [apply zs_cells_size| exact RP3| exact ZS| eapply rclient_range_mono; [| exact SRCR]; lia| exact SRCX]).
             assert (IS3 : rw_cells psegs m3 S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5))
               by (eapply rpres_rw_cells_n; [apply is_cells_size| exact RP3| exact IS| eapply rclient_range_mono; [| exact SR]; lia| exact SX]).
             assert (DST3 : rw_cells psegs m3 dst [CB 112 dj])
               by (eapply rpres_rw_cells_n; [reflexivity| exact RP3| exact DST| eapply rclient_range_mono; [| exact DSTR]; lia
                                             | intros a Ha HX; apply (DSTX a Ha); left; exact HX]).
             match type of FR0 with rw_cells _ _ ?A ?cs =>
               assert (FR1 : rw_cells psegs m3 A cs)
                 by (eapply rpres_rw_cells; [exact RP3| exact FR0| left; lia| simpl_sizes; intros a Ha HX; unfold hook_X, PAEF_BLOCK in HX; lia])
             end.
             clear FR0 ZS IS DST WC1 Z0 ZST ZZA ZZF ZOP Z1 ISTRM IMODE IB1 IWB IB2 IWH IB2' IWIN IB3 ILC IDC IB4 INX ZSh ISh DSTh.
             (* the new block apart from the regions (hidden: lia is exponential in visible disjunctions) *)
             pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP3 SRCR ltac:(nnkW) ASPq) as FZ1.
             pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP3 SR ltac:(nnkW) ASPq) as FZ2.
             pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP3 DSTR ltac:(nnkW) ASPq) as FZ3.
             unfold req_fa in FZ1, FZ2, FZ3.
             assert (FAz : hide ((A1 + (32 + 1 * 7176) <= src \/ src + 112 <= A1) /\ (A1 + (32 + 1 * 7176) <= S \/ S + 7176 <= A1)
                                 /\ (A1 + (32 + 1 * 7176) <= dst \/ dst + 112 <= A1))) by (unfold hide; exact (conj FZ1 (conj FZ2 FZ3))).
             clear FZ1 FZ2 FZ3.
             assert (RPm0 : forall mz, munch [(A1 + 32, A1 + 32 + 7176)] m3 mz -> wmono psegs m3 mz ->
                                       rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m3 mz).
             { intros mz MUz WMz. eapply rpres_of_munch'; [exact MUz| exact WMz|].
               intros a Ha HC HX. cbn [outside]. split; [| exact I].
               pose proof (fresh_apart_addr _ _ _ _ _ _ _ _ HP3 HC ltac:(lia)) as FAa.
               unfold req_fa in FAa. lia. }
             (* the first grant joins the table; the replay then reaches the zfree of block b *)
             apply evt_done. apply implM_modify_seq. cbn [replayD]. apply implM_getD'. cbv beta.
             rewrite d_blocks_sd. cbn [blk_lookup]. rewrite N.eqb_refl. cbn beta iota.
             apply implMD_bind_cps.
             apply implM_prefix'.
             (*        (3), the original: li a2,-4 ; beqz a0 (not taken) ; mv s0,a0 ; li a1,0 ; mv a2,s2 ; jal memset (+ 0x98, back to + 0x9c) *)
             zstep. zstep. bf BG1. zstep. zstep. zstep. zstep.
             eapply memset_Z0 with (D := A1 + 32) (n := 7176) (junk := body1); [lia| lia| lia| exact BODY1| exact MI3|].
             intros t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z m3z MUz WMz MIz NSZ.
             replace (ret_pc (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0x9c)))) with (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0x9c)))
               by (symmetry; apply ret_pc_even; [lia| reflexivity]).
             pose proof (RPm0 _ MUz WMz) as RPm. clear RPm0.
             (* everything at the memory after the fill, under the old names *)
             match type of ZS3 with rw_cells _ _ _ ?cs =>
               assert (ZS3z : rw_cells psegs m3z src cs)
                 by (unfold hide in FAz; destruct FAz as (F1 & _);
                     eapply rw_cells_transport_n; [apply zs_cells_size| exact ZS3| exact MUz| exact WMz| cbn; lia])
             end.
             match type of IS3 with rw_cells _ _ _ ?cs =>
               assert (IS3z : rw_cells psegs m3z S cs)
                 by (unfold hide in FAz; destruct FAz as (_ & F2 & _);
                     eapply rw_cells_transport_n; [apply is_cells_size| exact IS3| exact MUz| exact WMz| cbn; lia])
             end.
             assert (DST3z : rw_cells psegs m3z dst [CB 112 dj])
               by (unfold hide in FAz; destruct FAz as (_ & _ & F3);
                   eapply rw_cells_transport_n; [reflexivity| exact DST3| exact MUz| exact WMz| cbn; lia]).
             match type of FR1 with rw_cells _ _ ?A ?cs =>
               assert (FR1z : rw_cells psegs m3z A cs)
                 by (eapply rw_cells_transport; [exact FR1| exact MUz| exact WMz| cbn [disjoint_from]; simpl_sizes; lia])
             end.
             match type of ST3 with stk _ _ ?l ?h =>
               assert (ST3z : stk psegs m3z l h)
                 by (eapply stk_transport_disjoint; [exact ST3| exact MUz| exact WMz| cbn [disjoint_from]; lia])
             end.
             destruct (blk_munch_keeps _ _ _ _ _ _ _ (q1, A1, req_fa 1 7176) _ _ HP3 AEF3 ERR3 AUX3 MUz WMz
                         (or_introl eq_refl) ltac:(unfold req_fa; cbn; lia) ltac:(unfold req_fa; cbn; lia) ltac:(lia))
               as (HP3z & AEF3z & ERR3z & AUX3z).
             clear ZS3 IS3 DST3 FR1 ST3 MI3 HP3 AEF3 ERR3 AUX3 BODY1 FAz.
             rename ZS3z into ZS3, IS3z into IS3, DST3z into DST3, FR1z into FR1, ST3z into ST3, MIz into MI3,
                    HP3z into HP3, AEF3z into AEF3, ERR3z into ERR3, AUX3z into AUX3.
             clear body1. remember (repeat (Z_to_bv 8 0) (Z.to_nat 7176)) as body1 eqn:EB1 in NSZ. clear EB1. rename NSZ into BODY1.
        exact (copy_P3b d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH wbk HIWB HWIN LDh AL ZSB ISB ASPq DSB DISJ MU WM ST junk CHK B0 B1 USP HPR1 GB1 WNZ WB15 WINH WRANGE WNX WHV PW1 PW2 GB2 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 errv3 A1 FRM3 SO3 HDR1 RP3 RA1 RA2 RA3 RA4 RAh t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z m3z MUz WMz MI3 body1 BODY1 RPm ZS3 IS3 DST3 FR1 ST3 HP3 AEF3 ERR3 AUX3).
  Qed.
  (** copy_P4:      split of the walk lemma copy_walkP23_proof (              for G10): the proof text at that cut as a
      named lemma; premises = the context entries at the cut, in context order, with their context names (a
      let-bound name is a variable and its equation). Generated by             's                         (copy)
      from a Show dump. *)
  Lemma copy_P4 :
    forall (d : DS)
      (st : PState)
      (LB : list block)
      (LBL : list block)
      (m : mem)
      (ra : word)
      (sp : word)
      (gp : word)
      (tp : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (s0 : word)
      (s1 : word)
      (a2 : word)
      (a3 : word)
      (a4 : word)
      (a5 : word)
      (a6 : word)
      (a7 : word)
      (s2 : word)
      (s3 : word)
      (s4 : word)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (lo : Z)
      (ab : Z)
      (errv : word)
      (s : inflate_state)
      (src : Z)
      (dst : Z)
      (S : Z)
      (win : Z)
      (z0 : list byte)
      (z1 : list byte)
      (dj : list byte)
      (b1 : list byte)
      (b2 : list byte)
      (b2' : list byte)
      (b3 : list byte)
      (b4 : list byte)
      (b5 : list byte)
      (wb : list byte)
      (opq : Z)
      (mode : Z)
      (wbits : Z)
      (whave : Z)
      (lc : Z)
      (dc : Z)
      (nx : Z)
      (HP : RHEAP st (LB ++ LBL) m)
      (LBL0 : DslSpec.LibRepP.lbl_rel (d_blocks d) LBL)
      (m1 : mem)
      (AR : rw_cells psegs m1 AddrP.d_allocinj_armed [C1 (Z_to_bv 8 1)])
      (NC : rw_cells psegs m1 (AddrP.d_allocinj_armed + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))])
      (EL : rw_cells psegs m1 (AddrP.d_allocinj_armed + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))])
      (rest : list byte)
      (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat)
      (EXT : rw_cells psegs m1 AddrP.d_allocinj_ext [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])
      (ERR : rw_cells psegs m1 (addr! (AddrP.d_builtin_tls + 0x24)) [C4 errv])
      (AUX : rauxv_ok m ab)
      (MI : mem_inv psegs m1)
      (ATL : ATOP <= lo)
      (LOSP : lo + 16384 <= bv_unsigned sp)
      (SPAB : bv_unsigned sp <= ab)
      (AB : ab <= 2 ^ 47)
      (SP16 : bv_unsigned sp mod 16 = 0)
      (TP : tp = Z_to_bv 64 RATP)
      (RAE : bv_unsigned ra mod 2 = 0)
      (FRM : frm0 fc)
      (SCH : 0 <= d_sched32 d < 2 ^ 32)
      (AN0 : 0 <= d_alloc_n d)
      (AN1 : d_alloc_n d + 2 < 2 ^ 31)
      (CFG : Forall (fun b : Z => 0 <= b < 256) (d_cfg d))
      (IDS : ids_ok (d_blocks d) (d_alloc_n d))
      (SRC0 : 0 < src)
      (SRCH : src + 112 <= 2 ^ 47)
      (SRC8 : src mod 8 = 0)
      (SRCR : rclient_range (LB ++ LBL) (bv_unsigned sp) src 112)
      (SRCX : no_hookX src 112)
      (S0 : 0 < S)
      (SH47 : S + 7176 <= 2 ^ 47)
      (S8 : S mod 8 = 0)
      (SR : rclient_range (LB ++ LBL) (bv_unsigned sp) S 7176)
      (SX : no_hookX S 7176)
      (MD : 0 <= mode < 2 ^ 31)
      (WBR : 0 <= wbits < 2 ^ 32)
      (NX : codes_lo S <= nx <= codes_lo S + CODE_SIZE * ENOUGH)
      (LCR : 0 <= lc < 2 ^ 64)
      (DCR : 0 <= dc < 2 ^ 64)
      (WIN0 : 0 <= win)
      (DST0 : 0 < dst)
      (DSTH : dst + 112 <= 2 ^ 47)
      (DST8 : dst mod 8 = 0)
      (DSTR : rclient_range (LB ++ LBL) (bv_unsigned sp) dst 112)
      (DSTX : no_libX dst 112)
      (DSTA : dst + 112 <= ab)
      (DJ3 : win <> 0 -> dst + 112 <= win \/ win + 2 ^ wbits <= dst)
      (HMD : is_mode s = mode)
      (HWB : is_wbits s = wbits)
      (HWH : is_whave s = whave)
      (wbk : Prog.blk)
      (HIWB : is_window_blk s = Some wbk)
      (HWIN : win = 0 <-> Some wbk = None)
      (LDh : hide (in_codes S lc <-> in_codes S dc))
      (AL : 140735332483072 <= ATOP)
      (ZSB : 0 <= src /\ src + 112 <= 2 ^ 64)
      (ISB : 0 <= S /\ S + 7176 <= 2 ^ 64)
      (ASPq : ATOP <= bv_unsigned sp)
      (DSB : 0 <= dst /\ dst + 112 <= 2 ^ 64)
      (DISJ : hide ((bv_unsigned sp <= src \/ src + 112 <= ATOP) /\ (bv_unsigned sp <= S \/ S + 7176 <= ATOP) /\ (bv_unsigned sp <= dst \/ dst + 112 <= ATOP) /\ (dst + 112 <= src \/ src + 112 <= dst) /\ (dst + 112 <= S \/ S + 7176 <= dst)))
      (ZSh : hide (rw_cells psegs m src (zs_cells z0 S AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook opq z1)))
      (ISh : hide (rw_cells psegs m S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5)))
      (DSTh : hide (rw_cells psegs m dst [CB 112 dj]))
      (MU : munch [(bv_unsigned sp + -64, bv_unsigned sp)] m m1)
      (WM : wmono psegs m m1)
      (ST : stk psegs m1 lo (bv_unsigned sp + -64))
      (junk : list byte)
      (FR0 : rw_cells psegs m1 (bv_unsigned sp + -64) [CB 8 (firstn 8 (firstn 16 (firstn 24 (firstn 32 (firstn 40 (firstn 48 (firstn 56 junk))))))); C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])
      (ZS : rw_cells psegs m1 src (zs_cells z0 S AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook opq z1))
      (IS : rw_cells psegs m1 S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5))
      (DST : rw_cells psegs m1 dst [CB 112 dj])
      (Z0 : rw_cells psegs m1 src [CB 56 z0])
      (ZST : rw_cells psegs m1 (src + 56) [C8 (Z_to_bv 64 S)])
      (ZZA : rw_cells psegs m1 (src + 64) [C8 (Z_to_bv 64 AddrP.f_fa_zalloc_hook)])
      (ZZF : rw_cells psegs m1 (src + 72) [C8 (Z_to_bv 64 AddrP.f_fa_zfree_hook)])
      (ZOP : rw_cells psegs m1 (src + 80) [C8 (Z_to_bv 64 opq)])
      (Z1 : rw_cells psegs m1 (src + 88) [CB 24 z1])
      (ISTRM : rw_cells psegs m1 S [C8 (Z_to_bv 64 src)])
      (IMODE : rw_cells psegs m1 (S + 8) [C4 (Z_to_bv 64 mode)])
      (IB1 : rw_cells psegs m1 (S + 12) [CB 56 b1])
      (IWB : rw_cells psegs m1 (S + 68) [C4 (Z_to_bv 64 wbits)])
      (IB2 : rw_cells psegs m1 (S + 72) [CB 4 b2])
      (IWH : rw_cells psegs m1 (S + 76) [C4 (Z_to_bv 64 whave)])
      (IB2' : rw_cells psegs m1 (S + 80) [CB 8 b2'])
      (IWIN : rw_cells psegs m1 (S + 88) [C8 (Z_to_bv 64 win)])
      (IB3 : rw_cells psegs m1 (S + 96) [CB 24 b3])
      (ILC : rw_cells psegs m1 (S + 120) [C8 (Z_to_bv 64 lc)])
      (IDC : rw_cells psegs m1 (S + 128) [C8 (Z_to_bv 64 dc)])
      (IB4 : rw_cells psegs m1 (S + 136) [CB 24 b4])
      (INX : rw_cells psegs m1 (S + 160) [C8 (Z_to_bv 64 nx)])
      (CHK : 16180 <= mode <= 16211)
      (B0 : 16180 <= mode)
      (B1 : mode <= 16211)
      (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) = bv_unsigned sp - 64)
      (HPR1 : hook_preR d st (LB ++ LBL) m1 errv (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0x84))) (Z_to_bv 64 (bv_unsigned sp + -64)) tp fc lo ab)
      (GB1 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false)
      (WNZ : win <> 0)
      (WB15 : 0 <= wbits <= 23)
      (WINH : win + 2 ^ wbits <= 2 ^ 47)
      (WRANGE : rclient_range (LB ++ LBL) (bv_unsigned sp) win (2 ^ wbits))
      (WNX : no_hookX win (2 ^ wbits))
      (WHV : 0 <= whave <= 2 ^ wbits)
      (PW1 : 0 < 2 ^ wbits)
      (PW2 : 2 ^ wbits <= 2 ^ 23)
      (WC1 : hide (rw_cells psegs m1 win [CB (Z.to_nat (2 ^ wbits)) wb]))
      (GB2 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (m32 (d_alloc_n d + 1)) = false),
    evt psegs (fun ms' : machine_state => implM psegs (match Prog.mbind (Prog.MRet (Some (Z.to_N (m32 (d_alloc_n d + 1)), G0 (m32 (d_alloc_n d + 1))), {| zg_tick := m32 (m32 (d_alloc_n d + 1) + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (m32 (d_alloc_n d + 1))) (req_fa (2 ^ wbits) 1); ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |})) (fun p : option (Prog.blk * (Z -> Z)) * zghost => match p.1 with | Some (wb0, g) => ZIface.sret (Some (iset_window (iset_window_blk (iset_self_blk s (Z.to_N (d_alloc_n d))) (Some wb0)) (arr_blit (iarr_u8_of g 0 (2 ^ wbits)) 0 (is_window s) 0 (is_whave s))), Z_OK) | None => fun s12 : zghost => ZIface.sret (None, Z_MEM_ERROR) {| zg_tick := zg_tick s12; zg_sched32 := zg_sched32 s12; zg_cfg := zg_cfg s12; zg_log := ZF (Z.to_N (d_alloc_n d)) :: zg_log s12 |} end p.2) with | Prog.MRet (a, g) => replayD raw_malloc raw_free (rev (zg_log g));;; modify (fun d0 : DS => sd_alloc_n d0 (zg_tick g));;; ret a | _ => unrD end d) st (fun (r : option inflate_state * Z * DS) (st' : PState) (ms'0 : machine_state) => let '(os, rcv, d') := r in exists (t0' t1' t2' a1 a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), ms'0 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6') TEmpty) (Some a5') TEmpty) (Some t2') (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7') TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0') (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3') (TNode TEmpty (Some t4') TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6') TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2') (TNode TEmpty (Some t3') TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 rcv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1') (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4') (TNode TEmpty (Some t5') TEmpty))))) FR' (ret_pc ra) fc' None m' (seg_rom psegs) /\ frm0 fc' /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 2 /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb) /\ DslSpec.LibRepP.lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ - (2147483648) <= rcv < 2147483648 /\ match os with | Some s' => rcv = Z_OK /\ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' /\ Permutation.Permutation (map fst nb) (inf_blks s') /\ (exists (b : N) (ow : option N) (A : arr), s' = iset_window (iset_window_blk (iset_self_blk s b) ow) A /\ arr_len A = match ow with | Some _ => 2 ^ wbits | None => arr_len (is_window s) end /\ forall i : Z, 0 <= i < whave -> arr_get A i = arr_get (is_window s) i) /\ exists (blkS : block) (NS W' : Z), DslSpec.LibRepP.bmap (nb ++ d_blocks d) (NL ++ LBL) (is_self_blk s') = Some blkS /\ NS = blk_addr blkS + HOOK_HDR /\ In blkS NL /\ NS + 7176 <= blk_addr blkS + blk_size blkS /\ match is_window_blk s' with | Some bw => exists blkW : block, DslSpec.LibRepP.bmap (nb ++ d_blocks d) (NL ++ LBL) bw = Some blkW /\ W' = blk_addr blkW + HOOK_HDR /\ In blkW NL /\ W' + 2 ^ wbits <= blk_addr blkW + blk_size blkW | None => W' = 0 end /\ (W' = 0 <-> win = 0) /\ (dst + 112 <= NS \/ NS + 7176 <= dst) /\ (W' <> 0 -> (dst + 112 <= W' \/ W' + 2 ^ wbits <= dst) /\ (NS + 7176 <= W' \/ W' + 2 ^ wbits <= NS)) /\ rw_cells psegs m' NS (is_cells dst mode b1 wbits b2 whave b2' W' b3 (rebase S NS lc) (rebase S NS dc) b4 (NS + (nx - S)) b5) /\ rw_cells psegs m' dst (zs_cells z0 NS AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook opq z1) /\ (W' <> 0 -> exists wb' : list byte, rw_cells psegs m' W' [CB (Z.to_nat (2 ^ wbits)) wb'] /\ firstn (Z.to_nat whave) wb' = firstn (Z.to_nat whave) wb) | None => rcv <> Z_OK /\ nb = [] /\ NL = [] /\ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' /\ exists dj' : list byte, rw_cells psegs m' dst [CB 112 dj'] end) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some (Z_to_bv 64 31)) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some (Z_to_bv 64 src)) TEmpty) (Some (Z_to_bv 64 1)) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0x84)))) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 AddrP.f_fa_zalloc_hook)) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some (Z_to_bv 64 dst)) TEmpty) (Some (Z_to_bv 64 7176)) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -64))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 7176)) TEmpty) (Some (Z_to_bv 64 opq)) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 (mode - 16180))) (TNode TEmpty (Some t5) TEmpty))))) FR (Z_to_bv 64 AddrP.f_fa_zalloc_hook) fc None m1 (seg_rom psegs)).
  Proof.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH wbk HIWB HWIN LDh AL ZSB ISB ASPq DSB DISJ ZSh ISh DSTh MU WM ST junk FR0 ZS IS DST Z0 ZST ZZA ZZF ZOP Z1 ISTRM IMODE IB1 IWB IB2 IWH IB2' IWIN IB3 ILC IDC IB4 INX CHK B0 B1 USP HPR1 GB1 WNZ WB15 WINH WRANGE WNX WHV PW1 PW2 WC1 GB2.
             cbn [ZIface.sret rev app zg_log zg_tick replayD].
             apply evt_done. apply implMD_bind_cps. apply implMD_bind_cps.
             eapply implMD_liftP.
             { eapply ZAG with (dd := d) (LB := LB ++ LBL) (lo := lo) (ab := ab) (errv := errv) (items := 1) (size := 7176);
                 [exact HPR1| lia| lia| unfold HOOK_HDR; lia| exact GB1]. }
             cbv beta. intros r pst3 ms3 HR. destruct r as [q1|]; [| apply evt_done; apply implMD_unr].
             eapply evt_cut; [exact HR|]. cbv beta.
             intros ms4 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m3 & errv3 & A1
                         & E4 & FRM3 & HP3 & SO3 & HDR1 & (body1 & BODY1) & AEF3 & MI3 & ST3 & ERR3 & AUX3 & RP3).
             subst ms4. rewrite USP in RP3, ST3.
             replace (ret_pc (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0x84)))) with (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0x84)))
               by (symmetry; apply ret_pc_even; [lia| reflexivity]).
             pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q1, A1, req_fa 1 7176) HP3 (or_introl eq_refl)) as RG1.
             unfold rblock_range, req_fa in RG1. cbn [blk_addr blk_size fst snd] in RG1. destruct RG1 as (RA1 & RA2 & RA3 & RA4 & RA5).
             assert (RAh : hide (A1 + (32 + 1 * 7176) <= AddrP.img_lo \/ AddrP.img_hi <= A1)) by exact RA5. clear RA5.
             unfold HOOK_HDR in *.
             assert (ZS3 : rw_cells psegs m3 src (zs_cells z0 S AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook opq z1))
               by (eapply rpres_rw_cells_n; [apply zs_cells_size| exact RP3| exact ZS| eapply rclient_range_mono; [| exact SRCR]; lia| exact SRCX]).
             assert (IS3 : rw_cells psegs m3 S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5))
               by (eapply rpres_rw_cells_n; [apply is_cells_size| exact RP3| exact IS| eapply rclient_range_mono; [| exact SR]; lia| exact SX]).
             assert (DST3 : rw_cells psegs m3 dst [CB 112 dj])
               by (eapply rpres_rw_cells_n; [reflexivity| exact RP3| exact DST| eapply rclient_range_mono; [| exact DSTR]; lia
                                             | intros a Ha HX; apply (DSTX a Ha); left; exact HX]).
             assert (WC3 : hide (rw_cells psegs m3 win [CB (Z.to_nat (2^wbits)) wb]))
               by (eapply rpres_rw_cells_n; [apply cb_size; lia| exact RP3| exact WC1| eapply rclient_range_mono; [| exact WRANGE]; lia| exact WNX]).
             match type of FR0 with rw_cells _ _ ?A ?cs =>
               assert (FR1 : rw_cells psegs m3 A cs)
                 by (eapply rpres_rw_cells; [exact RP3| exact FR0| left; lia| simpl_sizes; intros a Ha HX; unfold hook_X, PAEF_BLOCK in HX; lia])
             end.
             clear FR0 ZS IS DST WC1 Z0 ZST ZZA ZZF ZOP Z1 ISTRM IMODE IB1 IWB IB2 IWH IB2' IWIN IB3 ILC IDC IB4 INX ZSh ISh DSTh.
             (* the new block apart from the regions (hidden: lia is exponential in visible disjunctions) *)
             pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP3 SRCR ltac:(nnkW) ASPq) as FZ1.
             pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP3 SR ltac:(nnkW) ASPq) as FZ2.
             pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP3 DSTR ltac:(nnkW) ASPq) as FZ3.
             pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP3 WRANGE ltac:(nnkW) ASPq) as FZ4.
             unfold req_fa in FZ1, FZ2, FZ3, FZ4.
             assert (FAz : hide ((A1 + (32 + 1 * 7176) <= src \/ src + 112 <= A1) /\ (A1 + (32 + 1 * 7176) <= S \/ S + 7176 <= A1)
                                 /\ (A1 + (32 + 1 * 7176) <= dst \/ dst + 112 <= A1) /\ (A1 + (32 + 1 * 7176) <= win \/ win + 2^wbits <= A1)))
               by (unfold hide; exact (conj FZ1 (conj FZ2 (conj FZ3 FZ4)))).
             clear FZ1 FZ2 FZ3 FZ4.
             assert (RPm0 : forall mz, munch [(A1 + 32, A1 + 32 + 7176)] m3 mz -> wmono psegs m3 mz ->
                                       rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m3 mz).
             { intros mz MUz WMz. eapply rpres_of_munch'; [exact MUz| exact WMz|].
               intros a Ha HC HX. cbn [outside]. split; [| exact I].
               pose proof (fresh_apart_addr _ _ _ _ _ _ _ _ HP3 HC ltac:(lia)) as FAa.
               unfold req_fa in FAa. lia. }
             (* the first grant joins the table now; then the window's malloc is the next model step *)
             apply evt_done. apply implM_modify_seq. cbn [replayD]. apply implMD_bind_cps.
             apply implM_prefix'.
             (*        (3), the original: li a2,-4 ; beqz a0 (not taken) ; mv s0,a0 ; li a1,0 ; mv a2,s2 ; jal memset (+ 0x98, back to + 0x9c) *)
             zstep. zstep. bf BG1. zstep. zstep. zstep. zstep.
             eapply memset_Z0 with (D := A1 + 32) (n := 7176) (junk := body1); [lia| lia| lia| exact BODY1| exact MI3|].
             intros t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z m3z MUz WMz MIz NSZ.
             replace (ret_pc (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0x9c)))) with (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0x9c)))
               by (symmetry; apply ret_pc_even; [lia| reflexivity]).
             pose proof (RPm0 _ MUz WMz) as RPm. clear RPm0.
             (* everything at the memory after the fill, under the old names *)
             match type of ZS3 with rw_cells _ _ _ ?cs =>
               assert (ZS3z : rw_cells psegs m3z src cs)
                 by (unfold hide in FAz; destruct FAz as (F1 & _);
                     eapply rw_cells_transport_n; [apply zs_cells_size| exact ZS3| exact MUz| exact WMz| cbn; lia])
             end.
             match type of IS3 with rw_cells _ _ _ ?cs =>
               assert (IS3z : rw_cells psegs m3z S cs)
                 by (unfold hide in FAz; destruct FAz as (_ & F2 & _);
                     eapply rw_cells_transport_n; [apply is_cells_size| exact IS3| exact MUz| exact WMz| cbn; lia])
             end.
             assert (DST3z : rw_cells psegs m3z dst [CB 112 dj])
               by (unfold hide in FAz; destruct FAz as (_ & _ & F3 & _);
                   eapply rw_cells_transport_n; [reflexivity| exact DST3| exact MUz| exact WMz| cbn; lia]).
             assert (WC3z : hide (rw_cells psegs m3z win [CB (Z.to_nat (2^wbits)) wb]))
               by (unfold hide in FAz, WC3 |- *; destruct FAz as (_ & _ & _ & F4);
                   eapply rw_cells_transport_n; [apply cb_size; lia| exact WC3| exact MUz| exact WMz| cbn [disjoint_from]; lia]).
             match type of FR1 with rw_cells _ _ ?A ?cs =>
               assert (FR1z : rw_cells psegs m3z A cs)
                 by (eapply rw_cells_transport; [exact FR1| exact MUz| exact WMz| cbn [disjoint_from]; simpl_sizes; lia])
             end.
             match type of ST3 with stk _ _ ?l ?h =>
               assert (ST3z : stk psegs m3z l h)
                 by (eapply stk_transport_disjoint; [exact ST3| exact MUz| exact WMz| cbn [disjoint_from]; lia])
             end.
             destruct (blk_munch_keeps _ _ _ _ _ _ _ (q1, A1, req_fa 1 7176) _ _ HP3 AEF3 ERR3 AUX3 MUz WMz
                         (or_introl eq_refl) ltac:(unfold req_fa; cbn; lia) ltac:(unfold req_fa; cbn; lia) ltac:(lia))
               as (HP3z & AEF3z & ERR3z & AUX3z).
             clear ZS3 IS3 DST3 WC3 FR1 ST3 MI3 HP3 AEF3 ERR3 AUX3 BODY1 FAz.
             rename ZS3z into ZS3, IS3z into IS3, DST3z into DST3, WC3z into WC3, FR1z into FR1, ST3z into ST3, MIz into MI3,
                    HP3z into HP3, AEF3z into AEF3, ERR3z into ERR3, AUX3z into AUX3.
             clear body1. remember (repeat (Z_to_bv 8 0) (Z.to_nat 7176)) as body1 eqn:EB1 in NSZ. clear EB1. rename NSZ into BODY1.
             (* zlib 1.4: ld a0 = S->window ; beqz ; lw a1 = wbits ; li a0,32 ; bgeu (trap) ;
                ld a3 = zalloc ; ld a0 = opaque ; li a2,1 ; sllw a1 ; li a2,1 ; jalr a3 *)
             pose proof IS3 as IS3'. apply is_cells_split in IS3'. destruct IS3' as (_ & _ & _ & IWB3 & _ & _ & _ & IWIN3 & _).
             pose proof ZS3 as ZS3'. apply zs_cells_split in ZS3'. destruct ZS3' as (_ & _ & ZZA3 & _ & ZOP3 & _).
             zstep. zstep. bf BG2.
             zstep. rewrite (zx32_small wbits) by lia.
             zstep. zstep. zstep. zstep.
             rewrite (sllw_pow23 wbits) by lia. zstep. zstep.
             clear IWB3 IWIN3 ZZA3 ZOP3.
             (* the window's zalloc through the hook: granted (the second tick) *)
             apply evt_done.
             eapply implMD_liftP.
             { pose proof ZAG as ZAG2. unfold zalloc_hook_granted in ZAG2. eapply ZAG2 with (dd := dd_tick d) (LB := (q1, A1, req_fa 1 7176) :: LB ++ LBL) (lo := lo) (ab := ab) (errv := errv3)
                 (items := 2^wbits) (size := 1); [| lia| lia| unfold HOOK_HDR; lia| exact GB2].
               unfold hook_preR. rewrite USP.
               split; [exact HP3|]. split; [exact AEF3|]. split; [exact ERR3|]. split; [exact AUX3|]. split; [exact MI3|].
               split; [exact ST3|]. split; [exact ATL|]. split; [unfold HOOK_STACK_P; lia|]. split; [lia|]. split; [exact AB|].
               split; [lia|]. split; [exact TP|]. split; [reflexivity|]. split; [exact FRM3|].
               split; [exact SCH|]. split; [unfold dd_tick; rewrite d_alloc_n_sd; rewrite m32_small by lia; lia|].
               split; [unfold dd_tick; rewrite d_alloc_n_sd; rewrite m32_small by lia; lia|]. exact CFG. }
             cbv beta. intros r pst4 ms5 HR2. destruct r as [q2|]; [| apply evt_done; apply implMD_unr].
             eapply evt_cut; [exact HR2|]. cbv beta.
             intros ms6 (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & FR'' & fc''
                         & m4 & errv4 & A2 & E6 & FRM4 & HP4 & SO4 & HDR2 & (body2 & BODY2) & AEF4 & MI4 & ST4 & ERR4 & AUX4 & RP4).
             subst ms6. rewrite USP in RP4, ST4.
             replace (ret_pc (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0xc0)))) with (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0xc0)))
               by (symmetry; apply ret_pc_even; [lia| reflexivity]).
             (* the model: the window's grant joins the table; then only the counter and the result are left *)
             apply evt_done. apply implM_modify_seq. apply implMD_ret.
             pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q2, A2, req_fa (2^wbits) 1) HP4 (or_introl eq_refl)) as RG2.
             unfold rblock_range, req_fa in RG2. cbn [blk_addr blk_size fst snd] in RG2. destruct RG2 as (RB1 & RB2 & RB3 & RB4 & RB5).
             assert (RBh : hide (A2 + (32 + 2^wbits * 1) <= AddrP.img_lo \/ AddrP.img_hi <= A2)) by exact RB5. clear RB5.
             unfold HOOK_HDR in *.
             (* the cells at m4, across the second hook (rpres over blk1 :: LB ++ LBL at sp - 64) *)
             assert (ZS4 : rw_cells psegs m4 src (zs_cells z0 S AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook opq z1))
               by (eapply rpres_rw_cells_n; [apply zs_cells_size| exact RP4| exact ZS3
                   | apply rclient_range_cons; eapply rclient_range_mono; [| exact SRCR]; lia| exact SRCX]).
             assert (IS4 : rw_cells psegs m4 S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5))
               by (eapply rpres_rw_cells_n; [apply is_cells_size| exact RP4| exact IS3
                   | apply rclient_range_cons; eapply rclient_range_mono; [| exact SR]; lia| exact SX]).
             assert (DST4 : rw_cells psegs m4 dst [CB 112 dj])
               by (eapply rpres_rw_cells_n; [reflexivity| exact RP4| exact DST3
                   | apply rclient_range_cons; eapply rclient_range_mono; [| exact DSTR]; lia
                   | intros a Ha HX; apply (DSTX a Ha); left; exact HX]).
             assert (WC4 : hide (rw_cells psegs m4 win [CB (Z.to_nat (2^wbits)) wb]))
               by (unfold hide in WC3 |- *; eapply rpres_rw_cells_n; [apply cb_size; lia| exact RP4| exact WC3
                   | apply rclient_range_cons; eapply rclient_range_mono; [| exact WRANGE]; lia| exact WNX]).
             assert (NSB4 : hide (rw_cells psegs m4 (A1 + 32) [CB (Z.to_nat (1 * 7176)) body1])).
             { unfold hide. eapply rpres_rw_cells_n; [apply cb_size; lia| exact RP4| exact BODY1| |].
               - right; right. exists (q1, A1, req_fa 1 7176). split; [left; reflexivity| cbn; unfold req_fa; lia].
               - unfold hide in RAh. intros a Ha HX. unfold hook_X, PAEF_BLOCK in HX. lia. }
             match type of FR1 with rw_cells _ _ ?A ?cs =>
               assert (FR4 : rw_cells psegs m4 A cs)
                 by (eapply rpres_rw_cells; [exact RP4| exact FR1| left; lia| simpl_sizes; intros a Ha HX; unfold hook_X, PAEF_BLOCK in HX; lia])
             end.
             clear ZS3 IS3 DST3 WC3 BODY1 FR1.
             (* the two new blocks apart from the regions and from each other (hidden: lia is exponential in disjunctions) *)
             pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP3 SRCR ltac:(nnkW) ASPq) as FA1.
             pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP3 SR ltac:(nnkW) ASPq) as FA2.
             pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP3 DSTR ltac:(nnkW) ASPq) as FA3.
             pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP3 WRANGE ltac:(nnkW) ASPq) as FA4.
             pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP4 (rclient_range_cons _ _ _ _ _ SRCR) ltac:(nnkW) ASPq) as FB1.
             pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP4 (rclient_range_cons _ _ _ _ _ SR) ltac:(nnkW) ASPq) as FB2.
             pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP4 (rclient_range_cons _ _ _ _ _ DSTR) ltac:(nnkW) ASPq) as FB3.
             pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP4 (rclient_range_cons _ _ _ _ _ WRANGE) ltac:(nnkW) ASPq) as FB4.
             assert (F12 : A2 + req_fa (2^wbits) 1 <= A1 \/ A1 + req_fa 1 7176 <= A2).
             { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP4) as ND. cbn [map] in ND.
               apply List.NoDup_cons_iff in ND. destruct ND as [NI _].
               assert (NE : blk_id (q2, A2, req_fa (2^wbits) 1) <> blk_id (q1, A1, req_fa 1 7176))
                 by (intros E; apply NI; rewrite E; left; reflexivity).
               pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP4 (or_introl eq_refl) (or_intror (or_introl eq_refl)) NE) as DJ.
               cbn [blk_addr blk_size fst snd] in DJ. exact DJ. }
             unfold req_fa in FA1, FA2, FA3, FA4, FB1, FB2, FB3, FB4, F12.
             assert (FAh : hide ((A1 + (32 + 1 * 7176) <= src \/ src + 112 <= A1) /\ (A1 + (32 + 1 * 7176) <= S \/ S + 7176 <= A1)
                                 /\ (A1 + (32 + 1 * 7176) <= dst \/ dst + 112 <= A1) /\ (A1 + (32 + 1 * 7176) <= win \/ win + 2^wbits <= A1)))
               by (unfold hide; exact (conj FA1 (conj FA2 (conj FA3 FA4)))).
             assert (FBh : hide ((A2 + (32 + 2^wbits * 1) <= src \/ src + 112 <= A2) /\ (A2 + (32 + 2^wbits * 1) <= S \/ S + 7176 <= A2)
                                 /\ (A2 + (32 + 2^wbits * 1) <= dst \/ dst + 112 <= A2) /\ (A2 + (32 + 2^wbits * 1) <= win \/ win + 2^wbits <= A2)
                                 /\ (A2 + (32 + 2^wbits * 1) <= A1 \/ A1 + (32 + 1 * 7176) <= A2)))
               by (unfold hide; exact (conj FB1 (conj FB2 (conj FB3 (conj FB4 F12))))).
             clear FA1 FA2 FA3 FA4 FB1 FB2 FB3 FB4 F12.
             assert (LWB : length wb = Z.to_nat (2^wbits))
               by (unfold hide in WC4; pose proof (rw_cells_wf _ _ _ WC4) as WF; cbn [cells_wf cell_wf] in WF; tauto).
             (* zlib 1.4: mv s3,a0 ; bnez a0 (taken) *)
             zstep. zstep. zstep. bt BG4.
             (*        (3): + 0x138 .. + 0xf4: the three memcpys and the field writes (ZiCopyTailP.copy_tailP, my edition) *)
        exact (copy_P4_tail d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH wbk HIWB HWIN LDh AL ZSB ISB ASPq DSB DISJ MU WM ST junk CHK B0 B1 USP HPR1 GB1 WNZ WB15 WINH WRANGE WNX WHV PW1 PW2 GB2 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 errv3 A1 FRM3 SO3 HDR1 RP3 RA1 RA2 RA3 RA4 RAh t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z m3z MUz WMz MI3 body1 RPm ST3 HP3 AEF3 ERR3 AUX3 q2 pst4 ms5 HR2 t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' FR'' fc'' m4 errv4 A2 FRM4 HP4 SO4 HDR2 body2 BODY2 AEF4 MI4 ST4 ERR4 AUX4 RP4 RB1 RB2 RB3 RB4 RBh ZS4 IS4 DST4 WC4 NSB4 FR4 FAh FBh LWB).
  Qed.
  (** copy_P2:      split of the walk lemma copy_walkP23_proof (              for G10): the proof text at that cut as a
      named lemma; premises = the context entries at the cut, in context order, with their context names (a
      let-bound name is a variable and its equation). Generated by             's                         (copy)
      from a Show dump. *)
  Lemma copy_P2 :
    forall (d : DS)
      (st : PState)
      (LB : list block)
      (LBL : list block)
      (m : mem)
      (ra : word)
      (sp : word)
      (gp : word)
      (tp : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (s0 : word)
      (s1 : word)
      (a2 : word)
      (a3 : word)
      (a4 : word)
      (a5 : word)
      (a6 : word)
      (a7 : word)
      (s2 : word)
      (s3 : word)
      (s4 : word)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (lo : Z)
      (ab : Z)
      (errv : word)
      (s : inflate_state)
      (src : Z)
      (dst : Z)
      (S : Z)
      (win : Z)
      (z0 : list byte)
      (z1 : list byte)
      (dj : list byte)
      (b1 : list byte)
      (b2 : list byte)
      (b2' : list byte)
      (b3 : list byte)
      (b4 : list byte)
      (b5 : list byte)
      (wb : list byte)
      (opq : Z)
      (mode : Z)
      (wbits : Z)
      (whave : Z)
      (lc : Z)
      (dc : Z)
      (nx : Z)
      (HP : RHEAP st (LB ++ LBL) m)
      (LBL0 : DslSpec.LibRepP.lbl_rel (d_blocks d) LBL)
      (m1 : mem)
      (AR : rw_cells psegs m1 AddrP.d_allocinj_armed [C1 (Z_to_bv 8 1)])
      (NC : rw_cells psegs m1 (AddrP.d_allocinj_armed + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))])
      (EL : rw_cells psegs m1 (AddrP.d_allocinj_armed + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))])
      (rest : list byte)
      (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat)
      (EXT : rw_cells psegs m1 AddrP.d_allocinj_ext [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])
      (ERR : rw_cells psegs m1 (addr! (AddrP.d_builtin_tls + 0x24)) [C4 errv])
      (AUX : rauxv_ok m ab)
      (MI : mem_inv psegs m1)
      (ATL : ATOP <= lo)
      (LOSP : lo + 16384 <= bv_unsigned sp)
      (SPAB : bv_unsigned sp <= ab)
      (AB : ab <= 2 ^ 47)
      (SP16 : bv_unsigned sp mod 16 = 0)
      (TP : tp = Z_to_bv 64 RATP)
      (RAE : bv_unsigned ra mod 2 = 0)
      (FRM : frm0 fc)
      (SCH : 0 <= d_sched32 d < 2 ^ 32)
      (AN0 : 0 <= d_alloc_n d)
      (AN1 : d_alloc_n d + 2 < 2 ^ 31)
      (CFG : Forall (fun b : Z => 0 <= b < 256) (d_cfg d))
      (IDS : ids_ok (d_blocks d) (d_alloc_n d))
      (SRC0 : 0 < src)
      (SRCH : src + 112 <= 2 ^ 47)
      (SRC8 : src mod 8 = 0)
      (SRCR : rclient_range (LB ++ LBL) (bv_unsigned sp) src 112)
      (SRCX : no_hookX src 112)
      (S0 : 0 < S)
      (SH47 : S + 7176 <= 2 ^ 47)
      (S8 : S mod 8 = 0)
      (SR : rclient_range (LB ++ LBL) (bv_unsigned sp) S 7176)
      (SX : no_hookX S 7176)
      (MD : 0 <= mode < 2 ^ 31)
      (WBR : 0 <= wbits < 2 ^ 32)
      (NX : codes_lo S <= nx <= codes_lo S + CODE_SIZE * ENOUGH)
      (LCR : 0 <= lc < 2 ^ 64)
      (DCR : 0 <= dc < 2 ^ 64)
      (WIN0 : 0 <= win)
      (WINP : win <> 0 -> 0 <= wbits <= 23 /\ win + 2 ^ wbits <= 2 ^ 47 /\ rw_cells psegs m win [CB (Z.to_nat (2 ^ wbits)) wb] /\ rclient_range (LB ++ LBL) (bv_unsigned sp) win (2 ^ wbits) /\ no_hookX win (2 ^ wbits) /\ 0 <= whave <= 2 ^ wbits)
      (DST0 : 0 < dst)
      (DSTH : dst + 112 <= 2 ^ 47)
      (DST8 : dst mod 8 = 0)
      (DSTR : rclient_range (LB ++ LBL) (bv_unsigned sp) dst 112)
      (DSTX : no_libX dst 112)
      (DSTA : dst + 112 <= ab)
      (DJ3 : win <> 0 -> dst + 112 <= win \/ win + 2 ^ wbits <= dst)
      (HMD : is_mode s = mode)
      (HWB : is_wbits s = wbits)
      (HWH : is_whave s = whave)
      (HIWB : is_window_blk s = None)
      (HWIN : win = 0 <-> @None Prog.blk = None)
      (LDh : hide (in_codes S lc <-> in_codes S dc))
      (AL : 140735332483072 <= ATOP)
      (ZSB : 0 <= src /\ src + 112 <= 2 ^ 64)
      (ISB : 0 <= S /\ S + 7176 <= 2 ^ 64)
      (ASPq : ATOP <= bv_unsigned sp)
      (DSB : 0 <= dst /\ dst + 112 <= 2 ^ 64)
      (DISJ : hide ((bv_unsigned sp <= src \/ src + 112 <= ATOP) /\ (bv_unsigned sp <= S \/ S + 7176 <= ATOP) /\ (bv_unsigned sp <= dst \/ dst + 112 <= ATOP) /\ (dst + 112 <= src \/ src + 112 <= dst) /\ (dst + 112 <= S \/ S + 7176 <= dst)))
      (ZSh : hide (rw_cells psegs m src (zs_cells z0 S AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook opq z1)))
      (ISh : hide (rw_cells psegs m S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5)))
      (DSTh : hide (rw_cells psegs m dst [CB 112 dj]))
      (MU : munch [(bv_unsigned sp + -64, bv_unsigned sp)] m m1)
      (WM : wmono psegs m m1)
      (ST : stk psegs m1 lo (bv_unsigned sp + -64))
      (junk : list byte)
      (FR0 : rw_cells psegs m1 (bv_unsigned sp + -64) [CB 8 (firstn 8 (firstn 16 (firstn 24 (firstn 32 (firstn 40 (firstn 48 (firstn 56 junk))))))); C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])
      (ZS : rw_cells psegs m1 src (zs_cells z0 S AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook opq z1))
      (IS : rw_cells psegs m1 S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5))
      (DST : rw_cells psegs m1 dst [CB 112 dj])
      (Z0 : rw_cells psegs m1 src [CB 56 z0])
      (ZST : rw_cells psegs m1 (src + 56) [C8 (Z_to_bv 64 S)])
      (ZZA : rw_cells psegs m1 (src + 64) [C8 (Z_to_bv 64 AddrP.f_fa_zalloc_hook)])
      (ZZF : rw_cells psegs m1 (src + 72) [C8 (Z_to_bv 64 AddrP.f_fa_zfree_hook)])
      (ZOP : rw_cells psegs m1 (src + 80) [C8 (Z_to_bv 64 opq)])
      (Z1 : rw_cells psegs m1 (src + 88) [CB 24 z1])
      (ISTRM : rw_cells psegs m1 S [C8 (Z_to_bv 64 src)])
      (IMODE : rw_cells psegs m1 (S + 8) [C4 (Z_to_bv 64 mode)])
      (IB1 : rw_cells psegs m1 (S + 12) [CB 56 b1])
      (IWB : rw_cells psegs m1 (S + 68) [C4 (Z_to_bv 64 wbits)])
      (IB2 : rw_cells psegs m1 (S + 72) [CB 4 b2])
      (IWH : rw_cells psegs m1 (S + 76) [C4 (Z_to_bv 64 whave)])
      (IB2' : rw_cells psegs m1 (S + 80) [CB 8 b2'])
      (IWIN : rw_cells psegs m1 (S + 88) [C8 (Z_to_bv 64 win)])
      (IB3 : rw_cells psegs m1 (S + 96) [CB 24 b3])
      (ILC : rw_cells psegs m1 (S + 120) [C8 (Z_to_bv 64 lc)])
      (IDC : rw_cells psegs m1 (S + 128) [C8 (Z_to_bv 64 dc)])
      (IB4 : rw_cells psegs m1 (S + 136) [CB 24 b4])
      (INX : rw_cells psegs m1 (S + 160) [C8 (Z_to_bv 64 nx)])
      (CHK : 16180 <= mode <= 16211)
      (B0 : 16180 <= mode)
      (B1 : mode <= 16211)
      (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) = bv_unsigned sp - 64)
      (HPR1 : hook_preR d st (LB ++ LBL) m1 errv (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0x84))) (Z_to_bv 64 (bv_unsigned sp + -64)) tp fc lo ab)
      (GB1 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false),
    evt psegs (fun ms' : machine_state => implM psegs (match ZIface.sret (Some (iset_self_blk s (Z.to_N (d_alloc_n d))), Z_OK) {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |} with | Prog.MRet (a, g) => replayD raw_malloc raw_free (rev (zg_log g));;; modify (fun d0 : DS => sd_alloc_n d0 (zg_tick g));;; ret a | _ => unrD end d) st (fun (r : option inflate_state * Z * DS) (st' : PState) (ms'0 : machine_state) => let '(os, rcv, d') := r in exists (t0' t1' t2' a1 a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), ms'0 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6') TEmpty) (Some a5') TEmpty) (Some t2') (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7') TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0') (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3') (TNode TEmpty (Some t4') TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6') TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2') (TNode TEmpty (Some t3') TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 rcv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1') (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4') (TNode TEmpty (Some t5') TEmpty))))) FR' (ret_pc ra) fc' None m' (seg_rom psegs) /\ frm0 fc' /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 2 /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb) /\ DslSpec.LibRepP.lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ - (2147483648) <= rcv < 2147483648 /\ match os with | Some s' => rcv = Z_OK /\ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' /\ Permutation.Permutation (map fst nb) (inf_blks s') /\ (exists (b : N) (ow : option N) (A : arr), s' = iset_window (iset_window_blk (iset_self_blk s b) ow) A /\ arr_len A = match ow with | Some _ => 2 ^ wbits | None => arr_len (is_window s) end /\ forall i : Z, 0 <= i < whave -> arr_get A i = arr_get (is_window s) i) /\ exists (blkS : block) (NS W' : Z), DslSpec.LibRepP.bmap (nb ++ d_blocks d) (NL ++ LBL) (is_self_blk s') = Some blkS /\ NS = blk_addr blkS + HOOK_HDR /\ In blkS NL /\ NS + 7176 <= blk_addr blkS + blk_size blkS /\ match is_window_blk s' with | Some bw => exists blkW : block, DslSpec.LibRepP.bmap (nb ++ d_blocks d) (NL ++ LBL) bw = Some blkW /\ W' = blk_addr blkW + HOOK_HDR /\ In blkW NL /\ W' + 2 ^ wbits <= blk_addr blkW + blk_size blkW | None => W' = 0 end /\ (W' = 0 <-> win = 0) /\ (dst + 112 <= NS \/ NS + 7176 <= dst) /\ (W' <> 0 -> (dst + 112 <= W' \/ W' + 2 ^ wbits <= dst) /\ (NS + 7176 <= W' \/ W' + 2 ^ wbits <= NS)) /\ rw_cells psegs m' NS (is_cells dst mode b1 wbits b2 whave b2' W' b3 (rebase S NS lc) (rebase S NS dc) b4 (NS + (nx - S)) b5) /\ rw_cells psegs m' dst (zs_cells z0 NS AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook opq z1) /\ (W' <> 0 -> exists wb' : list byte, rw_cells psegs m' W' [CB (Z.to_nat (2 ^ wbits)) wb'] /\ firstn (Z.to_nat whave) wb' = firstn (Z.to_nat whave) wb) | None => rcv <> Z_OK /\ nb = [] /\ NL = [] /\ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' /\ exists dj' : list byte, rw_cells psegs m' dst [CB 112 dj'] end) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some (Z_to_bv 64 31)) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some (Z_to_bv 64 src)) TEmpty) (Some (Z_to_bv 64 1)) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0x84)))) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 AddrP.f_fa_zalloc_hook)) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some (Z_to_bv 64 dst)) TEmpty) (Some (Z_to_bv 64 7176)) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -64))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 7176)) TEmpty) (Some (Z_to_bv 64 opq)) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 (mode - 16180))) (TNode TEmpty (Some t5) TEmpty))))) FR (Z_to_bv 64 AddrP.f_fa_zalloc_hook) fc None m1 (seg_rom psegs)).
  Proof.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 WINP DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH HIWB HWIN LDh AL ZSB ISB ASPq DSB DISJ ZSh ISh DSTh MU WM ST junk FR0 ZS IS DST Z0 ZST ZZA ZZF ZOP Z1 ISTRM IMODE IB1 IWB IB2 IWH IB2' IWIN IB3 ILC IDC IB4 INX CHK B0 B1 USP HPR1 GB1.
          assert (WZ : win = 0) by (apply HWIN; reflexivity). subst win.
          cbn [ZIface.sret rev app zg_log zg_tick replayD].
          apply evt_done. apply implMD_bind_cps. apply implMD_bind_cps.
          eapply implMD_liftP.
          { eapply ZAG with (dd := d) (LB := LB ++ LBL) (lo := lo) (ab := ab) (errv := errv) (items := 1) (size := 7176);
              [exact HPR1| lia| lia| unfold HOOK_HDR; lia| exact GB1]. }
          cbv beta. intros r pst3 ms3 HR. destruct r as [q1|]; [| apply evt_done; apply implMD_unr].
          eapply evt_cut; [exact HR|]. cbv beta.
          intros ms4 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m3 & errv3 & A1
                      & E4 & FRM3 & HP3 & SO3 & HDR1 & (body1 & BODY1) & AEF3 & MI3 & ST3 & ERR3 & AUX3 & RP3).
          subst ms4. rewrite USP in RP3, ST3.
          replace (ret_pc (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0x84)))) with (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0x84)))
            by (symmetry; apply ret_pc_even; [lia| reflexivity]).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q1, A1, req_fa 1 7176) HP3 (or_introl eq_refl)) as RG1.
          unfold rblock_range, req_fa in RG1. cbn [blk_addr blk_size fst snd] in RG1. destruct RG1 as (RA1 & RA2 & RA3 & RA4 & RA5).
          assert (RAh : hide (A1 + (32 + 1 * 7176) <= AddrP.img_lo \/ AddrP.img_hi <= A1)) by exact RA5. clear RA5.
          unfold HOOK_HDR in *.
          (* the regions and the frame at m3, across the hook (rpres at sp - 64) *)
          assert (ZS3 : rw_cells psegs m3 src (zs_cells z0 S AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook opq z1))
            by (eapply rpres_rw_cells_n; [apply zs_cells_size| exact RP3| exact ZS| eapply rclient_range_mono; [| exact SRCR]; lia| exact SRCX]).
          assert (IS3 : rw_cells psegs m3 S (is_cells src mode b1 wbits b2 whave b2' 0 b3 lc dc b4 nx b5))
            by (eapply rpres_rw_cells_n; [apply is_cells_size| exact RP3| exact IS| eapply rclient_range_mono; [| exact SR]; lia| exact SX]).
          assert (DST3 : rw_cells psegs m3 dst [CB 112 dj])
            by (eapply rpres_rw_cells_n; [reflexivity| exact RP3| exact DST| eapply rclient_range_mono; [| exact DSTR]; lia
                                          | intros a Ha HX; apply (DSTX a Ha); left; exact HX]).
          match type of FR0 with rw_cells _ _ ?A ?cs =>
            assert (FR1 : rw_cells psegs m3 A cs)
              by (eapply rpres_rw_cells; [exact RP3| exact FR0| left; lia| simpl_sizes; intros a Ha HX; unfold hook_X, PAEF_BLOCK in HX; lia])
          end.
          clear FR0 ZS IS DST Z0 ZST ZZA ZZF ZOP Z1 ISTRM IMODE IB1 IWB IB2 IWH IB2' IWIN IB3 ILC IDC IB4 INX ZSh ISh DSTh.
          (* the new block apart from the regions (kept hidden: lia is exponential in visible disjunctions) *)
          pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP3 SRCR ltac:(nnkW) ASPq) as FA1.
          pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP3 SR ltac:(nnkW) ASPq) as FA2.
          pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP3 DSTR ltac:(nnkW) ASPq) as FA3.
          unfold req_fa in FA1, FA2, FA3.
          assert (FAh : hide ((A1 + (32 + 1 * 7176) <= src \/ src + 112 <= A1) /\ (A1 + (32 + 1 * 7176) <= S \/ S + 7176 <= A1)
                              /\ (A1 + (32 + 1 * 7176) <= dst \/ dst + 112 <= A1))) by (unfold hide; exact (conj FA1 (conj FA2 FA3))).
          clear FA1 FA2 FA3.
          assert (RPm0 : forall mz, munch [(A1 + 32, A1 + 32 + 7176)] m3 mz -> wmono psegs m3 mz ->
                                    rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m3 mz).
          { intros mz MUz WMz. eapply rpres_of_munch'; [exact MUz| exact WMz|].
            intros a Ha HC HX. cbn [outside]. split; [| exact I].
            pose proof (fresh_apart_addr _ _ _ _ _ _ _ _ HP3 HC ltac:(lia)) as FAa.
            unfold req_fa in FAa. lia. }
          (*        (3), the original: li a2,-4 ; beqz a0 (not taken) ; mv s0,a0 ; li a1,0 ; mv a2,s2 ; jal memset (+ 0x98, back to + 0x9c) *)
          zstep. zstep. bf BG1. zstep. zstep. zstep. zstep.
          eapply memset_Z0 with (D := A1 + 32) (n := 7176) (junk := body1); [lia| lia| lia| exact BODY1| exact MI3|].
          intros t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z m3z MUz WMz MIz NSZ.
          replace (ret_pc (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0x9c)))) with (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0x9c)))
            by (symmetry; apply ret_pc_even; [lia| reflexivity]).
          pose proof (RPm0 _ MUz WMz) as RPm. clear RPm0.
          (* everything at the memory after the fill, under the old names *)
          match type of ZS3 with rw_cells _ _ _ ?cs =>
            assert (ZS3z : rw_cells psegs m3z src cs)
              by (unfold hide in FAh; destruct FAh as (F1 & _);
                  eapply rw_cells_transport_n; [apply zs_cells_size| exact ZS3| exact MUz| exact WMz| cbn; lia])
          end.
          match type of IS3 with rw_cells _ _ _ ?cs =>
            assert (IS3z : rw_cells psegs m3z S cs)
              by (unfold hide in FAh; destruct FAh as (_ & F2 & _);
                  eapply rw_cells_transport_n; [apply is_cells_size| exact IS3| exact MUz| exact WMz| cbn; lia])
          end.
          assert (DST3z : rw_cells psegs m3z dst [CB 112 dj])
            by (unfold hide in FAh; destruct FAh as (_ & _ & F3);
                eapply rw_cells_transport_n; [reflexivity| exact DST3| exact MUz| exact WMz| cbn; lia]).
          match type of FR1 with rw_cells _ _ ?A ?cs =>
            assert (FR1z : rw_cells psegs m3z A cs)
              by (eapply rw_cells_transport; [exact FR1| exact MUz| exact WMz| cbn [disjoint_from]; simpl_sizes; lia])
          end.
          match type of ST3 with stk _ _ ?l ?h =>
            assert (ST3z : stk psegs m3z l h)
              by (eapply stk_transport_disjoint; [exact ST3| exact MUz| exact WMz| cbn [disjoint_from]; lia])
          end.
          destruct (blk_munch_keeps _ _ _ _ _ _ _ (q1, A1, req_fa 1 7176) _ _ HP3 AEF3 ERR3 AUX3 MUz WMz
                      (or_introl eq_refl) ltac:(unfold req_fa; cbn; lia) ltac:(unfold req_fa; cbn; lia) ltac:(lia))
            as (HP3z & AEF3z & ERR3z & AUX3z).
          clear ZS3 IS3 DST3 FR1 ST3 MI3 HP3 AEF3 ERR3 AUX3 BODY1.
          rename ZS3z into ZS3, IS3z into IS3, DST3z into DST3, FR1z into FR1, ST3z into ST3, MIz into MI3,
                 HP3z into HP3, AEF3z into AEF3, ERR3z into ERR3, AUX3z into AUX3.
          clear body1. remember (repeat (Z_to_bv 8 0) (Z.to_nat 7176)) as body1 eqn:EB1 in NSZ. clear EB1. rename NSZ into BODY1.
          (* zlib 1.4: ld a0 = S->window (0) ; beqz (taken) ; + 0x13c: li s3,0 *)
          pose proof IS3 as IS3'. apply is_cells_split in IS3'. destruct IS3' as (_ & _ & _ & _ & _ & _ & _ & IWIN3 & _).
          zstep. zstep. bt BG2. zstep. zstep.
          clear IWIN3.
          (*        (3): + 0x138 .. + 0xf4: the three memcpys and the field writes (ZiCopyTailP.copy_tailP, my edition) *)
        exact (copy_P2_tail d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WINP WIN0 DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH HIWB HWIN LDh AL ZSB ISB ASPq DSB DISJ MU WM ST junk CHK B0 B1 USP HPR1 GB1 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 errv3 A1 FRM3 SO3 HDR1 RP3 RA1 RA2 RA3 RA4 RAh FAh t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z m3z MUz WMz MI3 body1 BODY1 RPm ZS3 IS3 DST3 FR1 ST3 HP3 AEF3 ERR3 AUX3).
  Qed.
  (** copy_P1:      split of the walk lemma copy_walkP23_proof (              for G10): the proof text at that cut as a
      named lemma; premises = the context entries at the cut, in context order, with their context names (a
      let-bound name is a variable and its equation). Generated by             's                         (copy)
      from a Show dump. *)
  Lemma copy_P1 :
    forall (d : DS)
      (st : PState)
      (LB : list block)
      (LBL : list block)
      (m : mem)
      (ra : word)
      (sp : word)
      (gp : word)
      (tp : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (s0 : word)
      (s1 : word)
      (a2 : word)
      (a3 : word)
      (a4 : word)
      (a5 : word)
      (a6 : word)
      (a7 : word)
      (s2 : word)
      (s3 : word)
      (s4 : word)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (lo : Z)
      (ab : Z)
      (errv : word)
      (s : inflate_state)
      (src : Z)
      (dst : Z)
      (S : Z)
      (win : Z)
      (z0 : list byte)
      (z1 : list byte)
      (dj : list byte)
      (b1 : list byte)
      (b2 : list byte)
      (b2' : list byte)
      (b3 : list byte)
      (b4 : list byte)
      (b5 : list byte)
      (wb : list byte)
      (opq : Z)
      (mode : Z)
      (wbits : Z)
      (whave : Z)
      (lc : Z)
      (dc : Z)
      (nx : Z)
      (HP : RHEAP st (LB ++ LBL) m)
      (LBL0 : DslSpec.LibRepP.lbl_rel (d_blocks d) LBL)
      (m1 : mem)
      (AR : rw_cells psegs m1 AddrP.d_allocinj_armed [C1 (Z_to_bv 8 1)])
      (NC : rw_cells psegs m1 (AddrP.d_allocinj_armed + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))])
      (EL : rw_cells psegs m1 (AddrP.d_allocinj_armed + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))])
      (rest : list byte)
      (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat)
      (EXT : rw_cells psegs m1 AddrP.d_allocinj_ext [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])
      (ERR : rw_cells psegs m1 (addr! (AddrP.d_builtin_tls + 0x24)) [C4 errv])
      (AUX : rauxv_ok m ab)
      (MI : mem_inv psegs m1)
      (ATL : ATOP <= lo)
      (LOSP : lo + 16384 <= bv_unsigned sp)
      (SPAB : bv_unsigned sp <= ab)
      (AB : ab <= 2 ^ 47)
      (SP16 : bv_unsigned sp mod 16 = 0)
      (TP : tp = Z_to_bv 64 RATP)
      (RAE : bv_unsigned ra mod 2 = 0)
      (FRM : frm0 fc)
      (SCH : 0 <= d_sched32 d < 2 ^ 32)
      (AN0 : 0 <= d_alloc_n d)
      (AN1 : d_alloc_n d + 2 < 2 ^ 31)
      (CFG : Forall (fun b : Z => 0 <= b < 256) (d_cfg d))
      (IDS : ids_ok (d_blocks d) (d_alloc_n d))
      (SRC0 : 0 < src)
      (SRCH : src + 112 <= 2 ^ 47)
      (SRC8 : src mod 8 = 0)
      (SRCR : rclient_range (LB ++ LBL) (bv_unsigned sp) src 112)
      (SRCX : no_hookX src 112)
      (S0 : 0 < S)
      (SH47 : S + 7176 <= 2 ^ 47)
      (S8 : S mod 8 = 0)
      (SR : rclient_range (LB ++ LBL) (bv_unsigned sp) S 7176)
      (SX : no_hookX S 7176)
      (MD : 0 <= mode < 2 ^ 31)
      (WBR : 0 <= wbits < 2 ^ 32)
      (NX : codes_lo S <= nx <= codes_lo S + CODE_SIZE * ENOUGH)
      (LCR : 0 <= lc < 2 ^ 64)
      (DCR : 0 <= dc < 2 ^ 64)
      (WIN0 : 0 <= win)
      (WINP : win <> 0 -> 0 <= wbits <= 23 /\ win + 2 ^ wbits <= 2 ^ 47 /\ rw_cells psegs m win [CB (Z.to_nat (2 ^ wbits)) wb] /\ rclient_range (LB ++ LBL) (bv_unsigned sp) win (2 ^ wbits) /\ no_hookX win (2 ^ wbits) /\ 0 <= whave <= 2 ^ wbits)
      (DST0 : 0 < dst)
      (DSTH : dst + 112 <= 2 ^ 47)
      (DST8 : dst mod 8 = 0)
      (DSTR : rclient_range (LB ++ LBL) (bv_unsigned sp) dst 112)
      (DSTX : no_libX dst 112)
      (DSTA : dst + 112 <= ab)
      (DJ3 : win <> 0 -> dst + 112 <= win \/ win + 2 ^ wbits <= dst)
      (HMD : is_mode s = mode)
      (HWB : is_wbits s = wbits)
      (HWH : is_whave s = whave)
      (HWIN : win = 0 <-> is_window_blk s = None)
      (LDh : hide (in_codes S lc <-> in_codes S dc))
      (AL : 140735332483072 <= ATOP)
      (ZSB : 0 <= src /\ src + 112 <= 2 ^ 64)
      (ISB : 0 <= S /\ S + 7176 <= 2 ^ 64)
      (ASPq : ATOP <= bv_unsigned sp)
      (DSB : 0 <= dst /\ dst + 112 <= 2 ^ 64)
      (DISJ : hide ((bv_unsigned sp <= src \/ src + 112 <= ATOP) /\ (bv_unsigned sp <= S \/ S + 7176 <= ATOP) /\ (bv_unsigned sp <= dst \/ dst + 112 <= ATOP) /\ (dst + 112 <= src \/ src + 112 <= dst) /\ (dst + 112 <= S \/ S + 7176 <= dst)))
      (ZSh : hide (rw_cells psegs m src (zs_cells z0 S AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook opq z1)))
      (ISh : hide (rw_cells psegs m S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5)))
      (DSTh : hide (rw_cells psegs m dst [CB 112 dj]))
      (MU : munch [(bv_unsigned sp + -64, bv_unsigned sp)] m m1)
      (WM : wmono psegs m m1)
      (ST : stk psegs m1 lo (bv_unsigned sp + -64))
      (junk : list byte)
      (FR0 : rw_cells psegs m1 (bv_unsigned sp + -64) [CB 8 (firstn 8 (firstn 16 (firstn 24 (firstn 32 (firstn 40 (firstn 48 (firstn 56 junk))))))); C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])
      (ZS : rw_cells psegs m1 src (zs_cells z0 S AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook opq z1))
      (IS : rw_cells psegs m1 S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5))
      (DST : rw_cells psegs m1 dst [CB 112 dj])
      (Z0 : rw_cells psegs m1 src [CB 56 z0])
      (ZST : rw_cells psegs m1 (src + 56) [C8 (Z_to_bv 64 S)])
      (ZZA : rw_cells psegs m1 (src + 64) [C8 (Z_to_bv 64 AddrP.f_fa_zalloc_hook)])
      (ZZF : rw_cells psegs m1 (src + 72) [C8 (Z_to_bv 64 AddrP.f_fa_zfree_hook)])
      (ZOP : rw_cells psegs m1 (src + 80) [C8 (Z_to_bv 64 opq)])
      (Z1 : rw_cells psegs m1 (src + 88) [CB 24 z1])
      (ISTRM : rw_cells psegs m1 S [C8 (Z_to_bv 64 src)])
      (IMODE : rw_cells psegs m1 (S + 8) [C4 (Z_to_bv 64 mode)])
      (IB1 : rw_cells psegs m1 (S + 12) [CB 56 b1])
      (IWB : rw_cells psegs m1 (S + 68) [C4 (Z_to_bv 64 wbits)])
      (IB2 : rw_cells psegs m1 (S + 72) [CB 4 b2])
      (IWH : rw_cells psegs m1 (S + 76) [C4 (Z_to_bv 64 whave)])
      (IB2' : rw_cells psegs m1 (S + 80) [CB 8 b2'])
      (IWIN : rw_cells psegs m1 (S + 88) [C8 (Z_to_bv 64 win)])
      (IB3 : rw_cells psegs m1 (S + 96) [CB 24 b3])
      (ILC : rw_cells psegs m1 (S + 120) [C8 (Z_to_bv 64 lc)])
      (IDC : rw_cells psegs m1 (S + 128) [C8 (Z_to_bv 64 dc)])
      (IB4 : rw_cells psegs m1 (S + 136) [CB 24 b4])
      (INX : rw_cells psegs m1 (S + 160) [C8 (Z_to_bv 64 nx)])
      (CHK : 16180 <= mode <= 16211)
      (B0 : 16180 <= mode)
      (B1 : mode <= 16211)
      (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) = bv_unsigned sp - 64)
      (HPR1 : hook_preR d st (LB ++ LBL) m1 errv (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0x84))) (Z_to_bv 64 (bv_unsigned sp + -64)) tp fc lo ab)
      (GB1 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = true),
    evt psegs (fun ms' : machine_state => implM psegs (match Prog.mbind (Prog.MRet (None, {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZD (d_alloc_n d)] |})) (fun p : option (Prog.blk * (Z -> Z)) * zghost => match p.1 with | Some (b, _) => match is_window_blk s with | Some _ => fun s12 : zghost => Prog.mbind (if allocinj_bit (zg_sched32 s12) (sched_ext (zg_cfg s12)) (zg_tick s12) then Prog.MRet (None, {| zg_tick := m32 (zg_tick s12 + 1); zg_sched32 := zg_sched32 s12; zg_cfg := zg_cfg s12; zg_log := ZD (zg_tick s12) :: zg_log s12 |}) else Prog.MRet (Some (Z.to_N (zg_tick s12), G0 (zg_tick s12)), {| zg_tick := m32 (zg_tick s12 + 1); zg_sched32 := zg_sched32 s12; zg_cfg := zg_cfg s12; zg_log := ZA (Z.to_N (zg_tick s12)) (req_fa (shl32 1 (is_wbits s)) 1) :: zg_log s12 |})) (fun p1 : option (Prog.blk * (Z -> Z)) * zghost => match p1.1 with | Some (wb0, g) => ZIface.sret (Some (iset_window (iset_window_blk (iset_self_blk s b) (Some wb0)) (arr_blit (iarr_u8_of g 0 (shl32 1 (is_wbits s))) 0 (is_window s) 0 (is_whave s))), Z_OK) | None => fun s13 : zghost => Prog.mbind (Prog.MRet ((), {| zg_tick := zg_tick s13; zg_sched32 := zg_sched32 s13; zg_cfg := zg_cfg s13; zg_log := ZF b :: zg_log s13 |})) (fun p2 : () * zghost => ZIface.sret ( None, Z_MEM_ERROR) p2.2) end p1.2) | None => ZIface.sret (Some (iset_self_blk s b), Z_OK) end | None => ZIface.sret (None, Z_MEM_ERROR) end p.2) with | Prog.MRet (a, g) => replayD raw_malloc raw_free (rev (zg_log g));;; modify (fun d0 : DS => sd_alloc_n d0 (zg_tick g));;; ret a | _ => unrD end d) st (fun (r : option inflate_state * Z * DS) (st' : PState) (ms'0 : machine_state) => let '(os, rcv, d') := r in exists (t0' t1' t2' a1 a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), ms'0 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6') TEmpty) (Some a5') TEmpty) (Some t2') (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7') TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0') (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3') (TNode TEmpty (Some t4') TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6') TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2') (TNode TEmpty (Some t3') TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 rcv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1') (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4') (TNode TEmpty (Some t5') TEmpty))))) FR' (ret_pc ra) fc' None m' (seg_rom psegs) /\ frm0 fc' /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 2 /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb) /\ DslSpec.LibRepP.lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ - (2147483648) <= rcv < 2147483648 /\ match os with | Some s' => rcv = Z_OK /\ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' /\ Permutation.Permutation (map fst nb) (inf_blks s') /\ (exists (b : N) (ow : option N) (A : arr), s' = iset_window (iset_window_blk (iset_self_blk s b) ow) A /\ arr_len A = match ow with | Some _ => 2 ^ wbits | None => arr_len (is_window s) end /\ forall i : Z, 0 <= i < whave -> arr_get A i = arr_get (is_window s) i) /\ exists (blkS : block) (NS W' : Z), DslSpec.LibRepP.bmap (nb ++ d_blocks d) (NL ++ LBL) (is_self_blk s') = Some blkS /\ NS = blk_addr blkS + HOOK_HDR /\ In blkS NL /\ NS + 7176 <= blk_addr blkS + blk_size blkS /\ match is_window_blk s' with | Some bw => exists blkW : block, DslSpec.LibRepP.bmap (nb ++ d_blocks d) (NL ++ LBL) bw = Some blkW /\ W' = blk_addr blkW + HOOK_HDR /\ In blkW NL /\ W' + 2 ^ wbits <= blk_addr blkW + blk_size blkW | None => W' = 0 end /\ (W' = 0 <-> win = 0) /\ (dst + 112 <= NS \/ NS + 7176 <= dst) /\ (W' <> 0 -> (dst + 112 <= W' \/ W' + 2 ^ wbits <= dst) /\ (NS + 7176 <= W' \/ W' + 2 ^ wbits <= NS)) /\ rw_cells psegs m' NS (is_cells dst mode b1 wbits b2 whave b2' W' b3 (rebase S NS lc) (rebase S NS dc) b4 (NS + (nx - S)) b5) /\ rw_cells psegs m' dst (zs_cells z0 NS AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook opq z1) /\ (W' <> 0 -> exists wb' : list byte, rw_cells psegs m' W' [CB (Z.to_nat (2 ^ wbits)) wb'] /\ firstn (Z.to_nat whave) wb' = firstn (Z.to_nat whave) wb) | None => rcv <> Z_OK /\ nb = [] /\ NL = [] /\ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' /\ exists dj' : list byte, rw_cells psegs m' dst [CB 112 dj'] end) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some (Z_to_bv 64 31)) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some (Z_to_bv 64 src)) TEmpty) (Some (Z_to_bv 64 1)) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0x84)))) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 AddrP.f_fa_zalloc_hook)) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some (Z_to_bv 64 dst)) TEmpty) (Some (Z_to_bv 64 7176)) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -64))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 7176)) TEmpty) (Some (Z_to_bv 64 opq)) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 (mode - 16180))) (TNode TEmpty (Some t5) TEmpty))))) FR (Z_to_bv 64 AddrP.f_fa_zalloc_hook) fc None m1 (seg_rom psegs)).
  Proof.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 WINP DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH HWIN LDh AL ZSB ISB ASPq DSB DISJ ZSh ISh DSTh MU WM ST junk FR0 ZS IS DST Z0 ZST ZZA ZZF ZOP Z1 ISTRM IMODE IB1 IWB IB2 IWH IB2' IWIN IB3 ILC IDC IB4 INX CHK B0 B1 USP HPR1 GB1.
        cbn [Prog.mbind fst snd].
        eapply evt_cut.
        { eapply ZAD with (dd := d) (LB := LB ++ LBL) (lo := lo) (ab := ab) (errv := errv) (items := 1) (size := 7176);
            [exact HPR1| lia| lia| unfold HOOK_HDR; lia| exact GB1]. }
        cbv beta. intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m2
                              & E1 & FRM' & HP' & ALLOCINJ' & MI' & ST' & ERR' & AUX' & RP').
        subst ms1. rewrite USP in RP', ST'.
        replace (ret_pc (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0x84)))) with (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0x84)))
          by (symmetry; apply ret_pc_even; [lia| reflexivity]).
        match type of FR0 with rw_cells _ _ ?A ?cs =>
          assert (FR1 : rw_cells psegs m2 A cs)
            by (eapply rpres_rw_cells; [exact RP'| exact FR0| left; lia| simpl_sizes; intros a Ha HX; unfold hook_X, PAEF_BLOCK in HX; lia])
        end.
        clear FR0.
        assert (DST2 : rw_cells psegs m2 dst [CB 112 dj])
          by (eapply rpres_rw_cells_n; [reflexivity| exact RP'| exact DST| eapply rclient_range_mono; [| exact DSTR]; lia
                                        | intros a Ha HX; apply (DSTX a Ha); left; exact HX]).
        assert (DA : dst + 112 <= bv_unsigned sp - 64 \/ bv_unsigned sp <= dst)
          by (unfold hide in DISJ; destruct DISJ as (_ & _ & DSTB & _); lia).
        (*        (3), the original: li a2,-4 ; beqz a0 (taken) -> + 0x124: li s0,0 ; mv a0,s4 ; j + 0xf0: the failure
           tail *)
        zstep. zstep. first [bt B9 | idtac].
        zstep. zstep. zstep.
        eapply copy_fail_tailP with (SP := bv_unsigned sp) (lo := lo) (dj := dj) (rc := -4);
          [exact ST'| exact MI'| lia| lia| exact FR1| exact DST2| lia| lia| exact DA|].
        intros m' dj' MUf WMf MIf STf DSTf.
        rewrite Z_to_bv_bv_unsigned.
        assert (SUBd : sub_fp [(dst + 56, dst + 64)] [(dst, dst + 112)]) by (intros x; cbn [outside fst snd]; lia).
        pose proof (munch_weaken _ _ _ _ SUBd MUf) as MUd.
        destruct (dst_munch_keeps _ _ _ _ _ _ _ (bv_unsigned sp) _ HP' ALLOCINJ' ERR' AUX' MUd WMf DSTR ltac:(lia) DSTX ltac:(lia) DSTA)
          as (HPz & AEFz & ERRz & AUXz & RPz).
        cbn [rev app zg_log replayD zg_tick].
        apply implM_ret_then. apply implM_modify_ret'. apply evt_done.
        do 18 eexists. exists (@nil (N * (bptr * Z))), (@nil block).
        split; [reflexivity|]. split; [exact FRM'|].
        split; [apply sd_alloc_n_selfx|].
        split; [rewrite d_alloc_n_sd; cbn [zg_tick]; rewrite m32_small by lia; lia|].
        split; [intros b []|]. split; [constructor|].
        split; [exact I|].
        split; [cbn [app]; exact HPz|].
        split; [reflexivity|].
        split; [unfold dd_tick in AEFz; exact AEFz|].
        split; [exact MIf|]. split; [exact STf|]. split; [exact ERRz|]. split; [exact AUXz|].
        split; [unfold Z_MEM_ERROR; lia|].
        split; [unfold Z_MEM_ERROR, Z_OK; lia|]. split; [reflexivity|]. split; [reflexivity|].
        split; [| exists dj'; exact DSTf].
        eapply rpres_trans.
        { eapply (PSpPres.rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo);
            [exact HP| exact MU| exact WM| constructor; [right; cbn [fst snd]; split; lia| constructor]| exact ATL| lia]. }
        eapply rpres_trans; [| exact RPz].
        eapply rpres_weaken; [exact RP'| lia| auto| intros a Ha; right; exact Ha].
  Qed.
  (** copy_P0:      split of the walk lemma copy_walkP23_proof (              for G10): the proof text at that cut as a
      named lemma; premises = the context entries at the cut, in context order, with their context names (a
      let-bound name is a variable and its equation). Generated by             's                         (copy)
      from a Show dump. *)
  Lemma copy_P0 :
    forall (d : DS)
      (st : PState)
      (LB : list block)
      (LBL : list block)
      (m : mem)
      (ra : word)
      (sp : word)
      (gp : word)
      (tp : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (s0 : word)
      (s1 : word)
      (a2 : word)
      (a3 : word)
      (a4 : word)
      (a5 : word)
      (a6 : word)
      (a7 : word)
      (s2 : word)
      (s3 : word)
      (s4 : word)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (lo : Z)
      (ab : Z)
      (errv : word)
      (s : inflate_state)
      (src : Z)
      (dst : Z)
      (S : Z)
      (win : Z)
      (z0 : list byte)
      (z1 : list byte)
      (dj : list byte)
      (b1 : list byte)
      (b2 : list byte)
      (b2' : list byte)
      (b3 : list byte)
      (b4 : list byte)
      (b5 : list byte)
      (wb : list byte)
      (opq : Z)
      (mode : Z)
      (wbits : Z)
      (whave : Z)
      (lc : Z)
      (dc : Z)
      (nx : Z)
      (HP : RHEAP st (LB ++ LBL) m)
      (LBL0 : DslSpec.LibRepP.lbl_rel (d_blocks d) LBL)
      (m0 : mem)
      (AR : rw_cells psegs m0 AddrP.d_allocinj_armed [C1 (Z_to_bv 8 1)])
      (NC : rw_cells psegs m0 (AddrP.d_allocinj_armed + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))])
      (EL : rw_cells psegs m0 (AddrP.d_allocinj_armed + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))])
      (rest : list byte)
      (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat)
      (EXT : rw_cells psegs m0 AddrP.d_allocinj_ext [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])
      (ERR : rw_cells psegs m0 (addr! (AddrP.d_builtin_tls + 0x24)) [C4 errv])
      (AUX : rauxv_ok m ab)
      (MI : mem_inv psegs m0)
      (ATL : ATOP <= lo)
      (LOSP : lo + 16384 <= bv_unsigned sp)
      (SPAB : bv_unsigned sp <= ab)
      (AB : ab <= 2 ^ 47)
      (SP16 : bv_unsigned sp mod 16 = 0)
      (TP : tp = Z_to_bv 64 RATP)
      (RAE : bv_unsigned ra mod 2 = 0)
      (FRM : frm0 fc)
      (SCH : 0 <= d_sched32 d < 2 ^ 32)
      (AN0 : 0 <= d_alloc_n d)
      (AN1 : d_alloc_n d + 2 < 2 ^ 31)
      (CFG : Forall (fun b : Z => 0 <= b < 256) (d_cfg d))
      (IDS : ids_ok (d_blocks d) (d_alloc_n d))
      (SRC0 : 0 < src)
      (SRCH : src + 112 <= 2 ^ 47)
      (SRC8 : src mod 8 = 0)
      (SRCR : rclient_range (LB ++ LBL) (bv_unsigned sp) src 112)
      (SRCX : no_hookX src 112)
      (S0 : 0 < S)
      (SH47 : S + 7176 <= 2 ^ 47)
      (S8 : S mod 8 = 0)
      (SR : rclient_range (LB ++ LBL) (bv_unsigned sp) S 7176)
      (SX : no_hookX S 7176)
      (MD : 0 <= mode < 2 ^ 31)
      (WBR : 0 <= wbits < 2 ^ 32)
      (NX : codes_lo S <= nx <= codes_lo S + CODE_SIZE * ENOUGH)
      (LCR : 0 <= lc < 2 ^ 64)
      (DCR : 0 <= dc < 2 ^ 64)
      (WIN0 : 0 <= win)
      (WINP : win <> 0 -> 0 <= wbits <= 23 /\ win + 2 ^ wbits <= 2 ^ 47 /\ rw_cells psegs m win [CB (Z.to_nat (2 ^ wbits)) wb] /\ rclient_range (LB ++ LBL) (bv_unsigned sp) win (2 ^ wbits) /\ no_hookX win (2 ^ wbits) /\ 0 <= whave <= 2 ^ wbits)
      (DST0 : 0 < dst)
      (DSTH : dst + 112 <= 2 ^ 47)
      (DST8 : dst mod 8 = 0)
      (DSTR : rclient_range (LB ++ LBL) (bv_unsigned sp) dst 112)
      (DSTX : no_libX dst 112)
      (DSTA : dst + 112 <= ab)
      (DJ3 : win <> 0 -> dst + 112 <= win \/ win + 2 ^ wbits <= dst)
      (HMD : is_mode s = mode)
      (HWB : is_wbits s = wbits)
      (HWH : is_whave s = whave)
      (HWIN : win = 0 <-> is_window_blk s = None)
      (LDh : hide (in_codes S lc <-> in_codes S dc))
      (AL : 140735332483072 <= ATOP)
      (ZSB : 0 <= src /\ src + 112 <= 2 ^ 64)
      (ISB : 0 <= S /\ S + 7176 <= 2 ^ 64)
      (ASPq : ATOP <= bv_unsigned sp)
      (DSB : 0 <= dst /\ dst + 112 <= 2 ^ 64)
      (DISJ : hide ((bv_unsigned sp <= src \/ src + 112 <= ATOP) /\ (bv_unsigned sp <= S \/ S + 7176 <= ATOP) /\ (bv_unsigned sp <= dst \/ dst + 112 <= ATOP) /\ (dst + 112 <= src \/ src + 112 <= dst) /\ (dst + 112 <= S \/ S + 7176 <= dst)))
      (ZSh : hide (rw_cells psegs m src (zs_cells z0 S AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook opq z1)))
      (ISh : hide (rw_cells psegs m S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5)))
      (DSTh : hide (rw_cells psegs m dst [CB 112 dj]))
      (MU : munch [(bv_unsigned sp + -64, bv_unsigned sp)] m m0)
      (WM : wmono psegs m m0)
      (ST : stk psegs m0 lo (bv_unsigned sp + -64))
      (junk : list byte)
      (FR0 : rw_cells psegs m0 (bv_unsigned sp + -64) [CB 8 (firstn 8 (firstn 16 (firstn 24 (firstn 32 (firstn 40 (firstn 48 (firstn 56 junk))))))); C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])
      (ZS : rw_cells psegs m0 src (zs_cells z0 S AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook opq z1))
      (IS : rw_cells psegs m0 S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5))
      (DST : rw_cells psegs m0 dst [CB 112 dj])
      (Z0 : rw_cells psegs m0 src [CB 56 z0])
      (ZST : rw_cells psegs m0 (src + 56) [C8 (Z_to_bv 64 S)])
      (ZZA : rw_cells psegs m0 (src + 64) [C8 (Z_to_bv 64 AddrP.f_fa_zalloc_hook)])
      (ZZF : rw_cells psegs m0 (src + 72) [C8 (Z_to_bv 64 AddrP.f_fa_zfree_hook)])
      (ZOP : rw_cells psegs m0 (src + 80) [C8 (Z_to_bv 64 opq)])
      (Z1 : rw_cells psegs m0 (src + 88) [CB 24 z1])
      (ISTRM : rw_cells psegs m0 S [C8 (Z_to_bv 64 src)])
      (IMODE : rw_cells psegs m0 (S + 8) [C4 (Z_to_bv 64 mode)])
      (IB1 : rw_cells psegs m0 (S + 12) [CB 56 b1])
      (IWB : rw_cells psegs m0 (S + 68) [C4 (Z_to_bv 64 wbits)])
      (IB2 : rw_cells psegs m0 (S + 72) [CB 4 b2])
      (IWH : rw_cells psegs m0 (S + 76) [C4 (Z_to_bv 64 whave)])
      (IB2' : rw_cells psegs m0 (S + 80) [CB 8 b2'])
      (IWIN : rw_cells psegs m0 (S + 88) [C8 (Z_to_bv 64 win)])
      (IB3 : rw_cells psegs m0 (S + 96) [CB 24 b3])
      (ILC : rw_cells psegs m0 (S + 120) [C8 (Z_to_bv 64 lc)])
      (IDC : rw_cells psegs m0 (S + 128) [C8 (Z_to_bv 64 dc)])
      (IB4 : rw_cells psegs m0 (S + 136) [CB 24 b4])
      (INX : rw_cells psegs m0 (S + 160) [C8 (Z_to_bv 64 nx)])
      (CHK : Inflate.inflateStateCheck s = true),
    implM psegs (match ZIface.sret (None, Z_STREAM_ERROR) {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |} with | Prog.MRet (a, g) => replayD raw_malloc raw_free (rev (zg_log g));;; modify (fun d0 : DS => sd_alloc_n d0 (zg_tick g));;; ret a | _ => unrD end d) st (fun (r : option inflate_state * Z * DS) (st' : PState) (ms' : machine_state) => let '(os, rcv, d') := r in exists (t0' t1' t2' a1 a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), ms' = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6') TEmpty) (Some a5') TEmpty) (Some t2') (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7') TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0') (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3') (TNode TEmpty (Some t4') TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6') TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2') (TNode TEmpty (Some t3') TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 rcv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1') (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4') (TNode TEmpty (Some t5') TEmpty))))) FR' (ret_pc ra) fc' None m' (seg_rom psegs) /\ frm0 fc' /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 2 /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb) /\ DslSpec.LibRepP.lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ - (2147483648) <= rcv < 2147483648 /\ match os with | Some s' => rcv = Z_OK /\ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' /\ Permutation.Permutation (map fst nb) (inf_blks s') /\ (exists (b : N) (ow : option N) (A : arr), s' = iset_window (iset_window_blk (iset_self_blk s b) ow) A /\ arr_len A = match ow with | Some _ => 2 ^ wbits | None => arr_len (is_window s) end /\ forall i : Z, 0 <= i < whave -> arr_get A i = arr_get (is_window s) i) /\ exists (blkS : block) (NS W' : Z), DslSpec.LibRepP.bmap (nb ++ d_blocks d) (NL ++ LBL) (is_self_blk s') = Some blkS /\ NS = blk_addr blkS + HOOK_HDR /\ In blkS NL /\ NS + 7176 <= blk_addr blkS + blk_size blkS /\ match is_window_blk s' with | Some bw => exists blkW : block, DslSpec.LibRepP.bmap (nb ++ d_blocks d) (NL ++ LBL) bw = Some blkW /\ W' = blk_addr blkW + HOOK_HDR /\ In blkW NL /\ W' + 2 ^ wbits <= blk_addr blkW + blk_size blkW | None => W' = 0 end /\ (W' = 0 <-> win = 0) /\ (dst + 112 <= NS \/ NS + 7176 <= dst) /\ (W' <> 0 -> (dst + 112 <= W' \/ W' + 2 ^ wbits <= dst) /\ (NS + 7176 <= W' \/ W' + 2 ^ wbits <= NS)) /\ rw_cells psegs m' NS (is_cells dst mode b1 wbits b2 whave b2' W' b3 (rebase S NS lc) (rebase S NS dc) b4 (NS + (nx - S)) b5) /\ rw_cells psegs m' dst (zs_cells z0 NS AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook opq z1) /\ (W' <> 0 -> exists wb' : list byte, rw_cells psegs m' W' [CB (Z.to_nat (2 ^ wbits)) wb'] /\ firstn (Z.to_nat whave) wb' = firstn (Z.to_nat whave) wb) | None => rcv <> Z_OK /\ nb = [] /\ NL = [] /\ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' /\ exists dj' : list byte, rw_cells psegs m' dst [CB 112 dj'] end) (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some (Z_to_bv 64 31)) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 src)) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 AddrP.f_fa_zalloc_hook)) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 (-2))) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -64))) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 dst)) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 (mode - 16180))) (TNode TEmpty (Some t5) TEmpty))))) FR (if (mode <? 16180) || (16211 <? mode) then Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0xec)) else Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0x64))) fc None m0 (seg_rom psegs)).
  Proof.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m0 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 WINP DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH HWIN LDh AL ZSB ISB ASPq DSB DISJ ZSh ISh DSTh MU WM ST junk FR0 ZS IS DST Z0 ZST ZZA ZZF ZOP Z1 ISTRM IMODE IB1 IWB IB2 IWH IB2' IWIN IB3 ILC IDC IB4 INX CHK.
      cbn [ZIface.sret]. apply implM_prefix'.
      unfold Inflate.inflateStateCheck in CHK. rewrite HMD in CHK. unfold HEAD, SYNC in CHK.
      apply orb_true_iff in CHK. rewrite !Z.ltb_lt in CHK.
      bt B8.
      (*        (3), the original: + 0xec li s0,0 ; then the failure tail (+ 0xf0): dest->state = NULL, the epilogue,
         mv a0,a2, ret (a0 = dst still, a2 = -2) *)
      zstep.
      assert (DA : dst + 112 <= bv_unsigned sp - 64 \/ bv_unsigned sp <= dst)
        by (unfold hide in DISJ; destruct DISJ as (_ & _ & DSTB & _); lia).
      match goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        assert (HPm : RHEAP st (LB ++ LBL) mm)
          by (eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM| constructor; [left; cbn [fst]; lia| constructor]]);
        assert (AUXm : rauxv_ok mm ab)
          by (eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM| unfold RAUXV_CELL; constructor; [cbn [fst snd]; lia| constructor]]);
        assert (AEFm : allocinj_cells psegs PAEF_BLOCK PAEF_EXT mm d)
          by (unfold allocinj_cells, PAEF_BLOCK, PAEF_EXT; split; [exact AR|]; split; [exact NC|]; split; [exact EL|];
              exists rest; split; [exact RL| exact EXT]);
        assert (ERRm : rw_cells psegs mm RERRNO [C4 errv]) by (unfold RERRNO; exact ERR)
      end.
      eapply copy_fail_tailP with (SP := bv_unsigned sp) (lo := lo) (dj := dj) (rc := -2);
        [exact ST| exact MI| lia| lia| exact FR0| exact DST| lia| lia| exact DA|].
      intros m' dj' MU' WM' MI' ST' DST'.
      rewrite Z_to_bv_bv_unsigned.
      assert (SUBd : sub_fp [(dst + 56, dst + 64)] [(dst, dst + 112)]) by (intros x; cbn [outside fst snd]; lia).
      pose proof (munch_weaken _ _ _ _ SUBd MU') as MUd.
      destruct (dst_munch_keeps _ _ _ _ _ _ _ (bv_unsigned sp) _ HPm AEFm ERRm AUXm MUd WM' DSTR ltac:(lia) DSTX ltac:(lia) DSTA)
        as (HPz & AEFz & ERRz & AUXz & RPz).
      cbn [rev zg_log replayD zg_tick].
      apply implM_ret_then. apply implM_modify_ret'. apply evt_done.
      do 18 eexists. exists (@nil (N * (bptr * Z))), (@nil block).
      split; [reflexivity|]. split; [exact FRM|].
      split; [apply sd_alloc_n_self0|].
      split; [cbn [sd_alloc_n d_alloc_n]; lia|].
      split; [intros b []|]. split; [constructor|].
      split; [exact I|].
      split; [cbn [app]; exact HPz|].
      split; [reflexivity|].
      split; [exact AEFz|].
      split; [exact MI'|]. split; [exact ST'|]. split; [exact ERRz|]. split; [exact AUXz|].
      split; [unfold Z_STREAM_ERROR; lia|].
      split; [unfold Z_STREAM_ERROR, Z_OK; lia|]. split; [reflexivity|]. split; [reflexivity|].
      split; [| exists dj'; exact DST'].
      eapply rpres_trans; [| exact RPz].
      eapply (PSpPres.rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo);
        [exact HP| exact MU| exact WM| constructor; [right; cbn [fst snd]; split; lia| constructor]| exact ATL| lia].
  Qed.
  (** copy_pass:      split of the walk lemma copy_walkP23_proof (              for G10): the proof text at that cut as a
      named lemma; premises = the context entries at the cut, in context order, with their context names (a
      let-bound name is a variable and its equation). Generated by             's                         (copy)
      from a Show dump. *)
  Lemma copy_pass :
    forall (d : DS)
      (st : PState)
      (LB : list block)
      (LBL : list block)
      (m : mem)
      (ra : word)
      (sp : word)
      (gp : word)
      (tp : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (s0 : word)
      (s1 : word)
      (a2 : word)
      (a3 : word)
      (a4 : word)
      (a5 : word)
      (a6 : word)
      (a7 : word)
      (s2 : word)
      (s3 : word)
      (s4 : word)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (lo : Z)
      (ab : Z)
      (errv : word)
      (s : inflate_state)
      (src : Z)
      (dst : Z)
      (S : Z)
      (win : Z)
      (z0 : list byte)
      (z1 : list byte)
      (dj : list byte)
      (b1 : list byte)
      (b2 : list byte)
      (b2' : list byte)
      (b3 : list byte)
      (b4 : list byte)
      (b5 : list byte)
      (wb : list byte)
      (opq : Z)
      (mode : Z)
      (wbits : Z)
      (whave : Z)
      (lc : Z)
      (dc : Z)
      (nx : Z)
      (HP : RHEAP st (LB ++ LBL) m)
      (LBL0 : DslSpec.LibRepP.lbl_rel (d_blocks d) LBL)
      (m0 : mem)
      (AR : rw_cells psegs m0 AddrP.d_allocinj_armed [C1 (Z_to_bv 8 1)])
      (NC : rw_cells psegs m0 (AddrP.d_allocinj_armed + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))])
      (EL : rw_cells psegs m0 (AddrP.d_allocinj_armed + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))])
      (rest : list byte)
      (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat)
      (EXT : rw_cells psegs m0 AddrP.d_allocinj_ext [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])
      (ERR : rw_cells psegs m0 (addr! (AddrP.d_builtin_tls + 0x24)) [C4 errv])
      (AUX : rauxv_ok m ab)
      (MI : mem_inv psegs m0)
      (ATL : ATOP <= lo)
      (LOSP : lo + 16384 <= bv_unsigned sp)
      (SPAB : bv_unsigned sp <= ab)
      (AB : ab <= 2 ^ 47)
      (SP16 : bv_unsigned sp mod 16 = 0)
      (TP : tp = Z_to_bv 64 RATP)
      (RAE : bv_unsigned ra mod 2 = 0)
      (FRM : frm0 fc)
      (SCH : 0 <= d_sched32 d < 2 ^ 32)
      (AN0 : 0 <= d_alloc_n d)
      (AN1 : d_alloc_n d + 2 < 2 ^ 31)
      (CFG : Forall (fun b : Z => 0 <= b < 256) (d_cfg d))
      (IDS : ids_ok (d_blocks d) (d_alloc_n d))
      (SRC0 : 0 < src)
      (SRCH : src + 112 <= 2 ^ 47)
      (SRC8 : src mod 8 = 0)
      (SRCR : rclient_range (LB ++ LBL) (bv_unsigned sp) src 112)
      (SRCX : no_hookX src 112)
      (S0 : 0 < S)
      (SH47 : S + 7176 <= 2 ^ 47)
      (S8 : S mod 8 = 0)
      (SR : rclient_range (LB ++ LBL) (bv_unsigned sp) S 7176)
      (SX : no_hookX S 7176)
      (MD : 0 <= mode < 2 ^ 31)
      (WBR : 0 <= wbits < 2 ^ 32)
      (NX : codes_lo S <= nx <= codes_lo S + CODE_SIZE * ENOUGH)
      (LCR : 0 <= lc < 2 ^ 64)
      (DCR : 0 <= dc < 2 ^ 64)
      (WIN0 : 0 <= win)
      (WINP : win <> 0 -> 0 <= wbits <= 23 /\ win + 2 ^ wbits <= 2 ^ 47 /\ rw_cells psegs m win [CB (Z.to_nat (2 ^ wbits)) wb] /\ rclient_range (LB ++ LBL) (bv_unsigned sp) win (2 ^ wbits) /\ no_hookX win (2 ^ wbits) /\ 0 <= whave <= 2 ^ wbits)
      (DST0 : 0 < dst)
      (DSTH : dst + 112 <= 2 ^ 47)
      (DST8 : dst mod 8 = 0)
      (DSTR : rclient_range (LB ++ LBL) (bv_unsigned sp) dst 112)
      (DSTX : no_libX dst 112)
      (DSTA : dst + 112 <= ab)
      (DJ3 : win <> 0 -> dst + 112 <= win \/ win + 2 ^ wbits <= dst)
      (HMD : is_mode s = mode)
      (HWB : is_wbits s = wbits)
      (HWH : is_whave s = whave)
      (HWIN : win = 0 <-> is_window_blk s = None)
      (LDh : hide (in_codes S lc <-> in_codes S dc))
      (AL : 140735332483072 <= ATOP)
      (ZSB : 0 <= src /\ src + 112 <= 2 ^ 64)
      (ISB : 0 <= S /\ S + 7176 <= 2 ^ 64)
      (ASPq : ATOP <= bv_unsigned sp)
      (DSB : 0 <= dst /\ dst + 112 <= 2 ^ 64)
      (DISJ : hide ((bv_unsigned sp <= src \/ src + 112 <= ATOP) /\ (bv_unsigned sp <= S \/ S + 7176 <= ATOP) /\ (bv_unsigned sp <= dst \/ dst + 112 <= ATOP) /\ (dst + 112 <= src \/ src + 112 <= dst) /\ (dst + 112 <= S \/ S + 7176 <= dst)))
      (ZSh : hide (rw_cells psegs m src (zs_cells z0 S AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook opq z1)))
      (ISh : hide (rw_cells psegs m S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5)))
      (DSTh : hide (rw_cells psegs m dst [CB 112 dj]))
      (MU : munch [(bv_unsigned sp + -64, bv_unsigned sp)] m m0)
      (WM : wmono psegs m m0)
      (ST : stk psegs m0 lo (bv_unsigned sp + -64))
      (junk : list byte)
      (FR0 : rw_cells psegs m0 (bv_unsigned sp + -64) [CB 8 (firstn 8 (firstn 16 (firstn 24 (firstn 32 (firstn 40 (firstn 48 (firstn 56 junk))))))); C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])
      (ZS : rw_cells psegs m0 src (zs_cells z0 S AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook opq z1))
      (IS : rw_cells psegs m0 S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5))
      (DST : rw_cells psegs m0 dst [CB 112 dj])
      (Z0 : rw_cells psegs m0 src [CB 56 z0])
      (ZST : rw_cells psegs m0 (src + 56) [C8 (Z_to_bv 64 S)])
      (ZZA : rw_cells psegs m0 (src + 64) [C8 (Z_to_bv 64 AddrP.f_fa_zalloc_hook)])
      (ZZF : rw_cells psegs m0 (src + 72) [C8 (Z_to_bv 64 AddrP.f_fa_zfree_hook)])
      (ZOP : rw_cells psegs m0 (src + 80) [C8 (Z_to_bv 64 opq)])
      (Z1 : rw_cells psegs m0 (src + 88) [CB 24 z1])
      (ISTRM : rw_cells psegs m0 S [C8 (Z_to_bv 64 src)])
      (IMODE : rw_cells psegs m0 (S + 8) [C4 (Z_to_bv 64 mode)])
      (IB1 : rw_cells psegs m0 (S + 12) [CB 56 b1])
      (IWB : rw_cells psegs m0 (S + 68) [C4 (Z_to_bv 64 wbits)])
      (IB2 : rw_cells psegs m0 (S + 72) [CB 4 b2])
      (IWH : rw_cells psegs m0 (S + 76) [C4 (Z_to_bv 64 whave)])
      (IB2' : rw_cells psegs m0 (S + 80) [CB 8 b2'])
      (IWIN : rw_cells psegs m0 (S + 88) [C8 (Z_to_bv 64 win)])
      (IB3 : rw_cells psegs m0 (S + 96) [CB 24 b3])
      (ILC : rw_cells psegs m0 (S + 120) [C8 (Z_to_bv 64 lc)])
      (IDC : rw_cells psegs m0 (S + 128) [C8 (Z_to_bv 64 dc)])
      (IB4 : rw_cells psegs m0 (S + 136) [CB 24 b4])
      (INX : rw_cells psegs m0 (S + 160) [C8 (Z_to_bv 64 nx)])
      (CHK : Inflate.inflateStateCheck s = false),
    implM psegs (match sbind (zalloc (hooksD req_fa G0) 1 SIZEOF_inflate_state) (fun r : option (Prog.blk * (Z -> Z)) => match r with | Some (b, _) => match is_window_blk s with | Some _ => sbind (zalloc (hooksD req_fa G0) (shl32 1 (is_wbits s)) 1) (fun r2 : option (Prog.blk * (Z -> Z)) => match r2 with | Some (wb0, g) => ZIface.sret (Some (iset_window (iset_window_blk (iset_self_blk s b) (Some wb0)) (arr_blit (iarr_u8_of g 0 (shl32 1 (is_wbits s))) 0 (is_window s) 0 (is_whave s))), Z_OK) | None => sbind (zfree (hooksD req_fa G0) b) (fun _ : () => ZIface.sret (None, Z_MEM_ERROR)) end) | None => ZIface.sret (Some (iset_self_blk s b), Z_OK) end | None => ZIface.sret (None, Z_MEM_ERROR) end) {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |} with | Prog.MRet (a, g) => replayD raw_malloc raw_free (rev (zg_log g));;; modify (fun d0 : DS => sd_alloc_n d0 (zg_tick g));;; ret a | _ => unrD end d) st (fun (r : option inflate_state * Z * DS) (st' : PState) (ms' : machine_state) => let '(os, rcv, d') := r in exists (t0' t1' t2' a1 a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), ms' = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6') TEmpty) (Some a5') TEmpty) (Some t2') (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7') TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0') (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3') (TNode TEmpty (Some t4') TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6') TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2') (TNode TEmpty (Some t3') TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 rcv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1') (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4') (TNode TEmpty (Some t5') TEmpty))))) FR' (ret_pc ra) fc' None m' (seg_rom psegs) /\ frm0 fc' /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 2 /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb) /\ DslSpec.LibRepP.lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ - (2147483648) <= rcv < 2147483648 /\ match os with | Some s' => rcv = Z_OK /\ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' /\ Permutation.Permutation (map fst nb) (inf_blks s') /\ (exists (b : N) (ow : option N) (A : arr), s' = iset_window (iset_window_blk (iset_self_blk s b) ow) A /\ arr_len A = match ow with | Some _ => 2 ^ wbits | None => arr_len (is_window s) end /\ forall i : Z, 0 <= i < whave -> arr_get A i = arr_get (is_window s) i) /\ exists (blkS : block) (NS W' : Z), DslSpec.LibRepP.bmap (nb ++ d_blocks d) (NL ++ LBL) (is_self_blk s') = Some blkS /\ NS = blk_addr blkS + HOOK_HDR /\ In blkS NL /\ NS + 7176 <= blk_addr blkS + blk_size blkS /\ match is_window_blk s' with | Some bw => exists blkW : block, DslSpec.LibRepP.bmap (nb ++ d_blocks d) (NL ++ LBL) bw = Some blkW /\ W' = blk_addr blkW + HOOK_HDR /\ In blkW NL /\ W' + 2 ^ wbits <= blk_addr blkW + blk_size blkW | None => W' = 0 end /\ (W' = 0 <-> win = 0) /\ (dst + 112 <= NS \/ NS + 7176 <= dst) /\ (W' <> 0 -> (dst + 112 <= W' \/ W' + 2 ^ wbits <= dst) /\ (NS + 7176 <= W' \/ W' + 2 ^ wbits <= NS)) /\ rw_cells psegs m' NS (is_cells dst mode b1 wbits b2 whave b2' W' b3 (rebase S NS lc) (rebase S NS dc) b4 (NS + (nx - S)) b5) /\ rw_cells psegs m' dst (zs_cells z0 NS AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook opq z1) /\ (W' <> 0 -> exists wb' : list byte, rw_cells psegs m' W' [CB (Z.to_nat (2 ^ wbits)) wb'] /\ firstn (Z.to_nat whave) wb' = firstn (Z.to_nat whave) wb) | None => rcv <> Z_OK /\ nb = [] /\ NL = [] /\ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' /\ exists dj' : list byte, rw_cells psegs m' dst [CB 112 dj'] end) (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some (Z_to_bv 64 31)) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 src)) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 AddrP.f_fa_zalloc_hook)) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 (-2))) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -64))) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 dst)) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 (mode - 16180))) (TNode TEmpty (Some t5) TEmpty))))) FR (if (mode <? 16180) || (16211 <? mode) then Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0xec)) else Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0x64))) fc None m0 (seg_rom psegs)).
  Proof.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m0 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 WINP DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH HWIN LDh AL ZSB ISB ASPq DSB DISJ ZSh ISh DSTh MU WM ST junk FR0 ZS IS DST Z0 ZST ZZA ZZF ZOP Z1 ISTRM IMODE IB1 IWB IB2 IWH IB2' IWIN IB3 ILC IDC IB4 INX CHK.
      unfold Inflate.inflateStateCheck in CHK. rewrite HMD in CHK. unfold HEAD, SYNC in CHK.
      apply orb_false_iff in CHK. rewrite !Z.ltb_ge in CHK.
      apply implM_prefix'.
      bf B8.
      (*        (3), the original: mv s4,a0 ; mv s3,a1 ; ld a0 = opaque ; lui a1,2 ; addw s2 = 7176 ; li a1,1 ;
         mv a2,s2 ; jalr a3 (the zalloc hook, + 0x80; it returns to + 0x84) *)
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      match goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => first [constr_eq mm m1 | rename mm into m1] end.
      assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) = bv_unsigned sp - 64) by (rewrite unsigned_lit by lia; lia).
      assert (HPR1 : hook_preR d st (LB ++ LBL) m1 errv (Z_to_bv 64 (addr! (AddrP.f_inflateCopy + 0x84)))
                       (Z_to_bv 64 (bv_unsigned sp + -64)) tp fc lo ab).
      { unfold hook_preR. rewrite USP.
        split; [eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM| constructor; [left; cbn [fst]; lia| constructor]]|].
        split; [unfold allocinj_cells, PAEF_BLOCK, PAEF_EXT; split; [exact AR|]; split; [exact NC|]; split; [exact EL|];
                exists rest; split; [exact RL| exact EXT]|].
        split; [unfold RERRNO; exact ERR|].
        split; [eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM| unfold RAUXV_CELL; constructor; [cbn [fst snd]; lia| constructor]]|].
        split; [exact MI|].
        split; [match type of ST with stk _ _ _ ?h => replace (bv_unsigned sp - 64) with h by lia; exact ST end|].
        split; [exact ATL|]. split; [unfold HOOK_STACK_P; lia|]. split; [lia|]. split; [exact AB|].
        split; [lia|]. split; [exact TP|]. split; [reflexivity|]. split; [exact FRM|].
        split; [exact SCH|]. split; [exact AN0|]. split; [lia|]. exact CFG. }
      unfold ZIface.sbind. cbv beta. cbn [zalloc zfree hooksD zg_tick zg_sched32 zg_cfg zg_log].
      destruct (allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d)) eqn:GB1.
      + (* P1: the state's zalloc is refused: Z_MEM_ERROR *)
        exact (copy_P1 d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 WINP DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH HWIN LDh AL ZSB ISB ASPq DSB DISJ ZSh ISh DSTh MU WM ST junk FR0 ZS IS DST Z0 ZST ZZA ZZF ZOP Z1 ISTRM IMODE IB1 IWB IB2 IWH IB2' IWIN IB3 ILC IDC IB4 INX CHK B0 B1 USP HPR1 GB1).
      + (* the state's zalloc is granted *)
        cbn [Prog.mbind fst snd].
        destruct (is_window_blk s) as [wbk|] eqn:HIWB.
        * (* the source has a window: its zalloc (the second tick) *)
          assert (WNZ : win <> 0) by (intros E; apply HWIN in E; congruence).
          destruct (WINP WNZ) as (WB15 & WINH & WCELL & WRANGE & WNX & WHV). clear WINP.
          rewrite HWB, (shl32_pow23 wbits) by lia.
          unfold ZIface.sbind. cbv beta. cbn [zalloc zfree hooksD zg_tick zg_sched32 zg_cfg zg_log Prog.mbind fst snd].
          assert (PW1 : 0 < 2^wbits) by (apply Z.pow_pos_nonneg; lia).
          assert (PW2 : 2^wbits <= 2^23) by (apply Z.pow_le_mono_r; lia).
          (* the window's cells at m1 (across the six saves) *)
          assert (WC1 : hide (rw_cells psegs m1 win [CB (Z.to_nat (2^wbits)) wb]))
            by (pose proof (rclient_below_or_above _ _ _ _ _ _ HP WRANGE) as WB;
                eapply rw_cells_transport_n; [apply cb_size; lia| exact WCELL| exact MU| exact WM| cbn [disjoint_from]; lia]).
          clear WCELL.
          destruct (allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (m32 (d_alloc_n d + 1))) eqn:GB2.
          -- (* P3: the window is refused: the state block is freed, Z_MEM_ERROR *)
        exact (copy_P3 d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH wbk HIWB HWIN LDh AL ZSB ISB ASPq DSB DISJ ZSh ISh DSTh MU WM ST junk FR0 ZS IS DST Z0 ZST ZZA ZZF ZOP Z1 ISTRM IMODE IB1 IWB IB2 IWH IB2' IWIN IB3 ILC IDC IB4 INX CHK B0 B1 USP HPR1 GB1 WNZ WB15 WINH WRANGE WNX WHV PW1 PW2 WC1 GB2).
          -- (* P4: both grants: Z_OK with the copy's state and window *)
        exact (copy_P4 d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH wbk HIWB HWIN LDh AL ZSB ISB ASPq DSB DISJ ZSh ISh DSTh MU WM ST junk FR0 ZS IS DST Z0 ZST ZZA ZZF ZOP Z1 ISTRM IMODE IB1 IWB IB2 IWH IB2' IWIN IB3 ILC IDC IB4 INX CHK B0 B1 USP HPR1 GB1 WNZ WB15 WINH WRANGE WNX WHV PW1 PW2 WC1 GB2).
        * (* P2: no window: Z_OK with the copy's state only *)
        exact (copy_P2 d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 WINP DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH HIWB HWIN LDh AL ZSB ISB ASPq DSB DISJ ZSh ISh DSTh MU WM ST junk FR0 ZS IS DST Z0 ZST ZZA ZZF ZOP Z1 ISTRM IMODE IB1 IWB IB2 IWH IB2' IWIN IB3 ILC IDC IB4 INX CHK B0 B1 USP HPR1 GB1).
  Qed.
  Theorem copy_walkP23_proof : copy_walkP23.
  Proof.
    unfold copy_walkP23. intros until nx.
    intros HP LBL0 ALLOCINJ ERR AUX MI ST ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS
      ZS SRC0 SRCH SRC8 SRCR SRCX IS S0 SH47 S8 SR SX MD WBR NX LCR DCR LD WIN0 WINP DST DST0 DSTH DST8 DSTR DSTX DSTA DJ1 DJ2 DJ3 HMD HWB HWH HWIN.
    (*        (1): the premise, out of lia's sight *)
    assert (LDh : hide (in_codes S lc <-> in_codes S dc)) by exact LD. clear LD.
    destruct ALLOCINJ as (AR & NC & EL & (rest & RL & EXT)).
    unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT. unfold RERRNO in ERR.
    pose proof (@ATOP_lo rc) as AL.
    unfold ZC_STACK_P in LOSP. unfold ZS_SIZE, IST_SIZE in *.
    pose proof (rclient_below_or_above _ _ _ _ _ _ HP SRCR) as SRCB.
    pose proof (rclient_below_or_above _ _ _ _ _ _ HP SR) as SB.
    pose proof (rclient_below_or_above _ _ _ _ _ _ HP DSTR) as DSTB.
    pose proof (rw_cells_bound _ _ _ _ ZS) as ZSB. rewrite zs_cells_size in ZSB.
    pose proof (rw_cells_bound _ _ _ _ IS) as ISB. rewrite is_cells_size in ISB.
    assert (ASPq : ATOP <= bv_unsigned sp) by (clear - ATL LOSP; lia).   (*     speed: fresh_apart's ATOP <= SP, once *)
    pose proof (rw_cells_bound _ _ _ _ DST) as DSB. change (Z.of_nat (cells_size [CB 112 dj])) with 112 in DSB.
    (* every disjunction and every region cell hidden from the stepper (see [hide]) *)
    assert (DISJ : hide ((bv_unsigned sp <= src \/ src + 112 <= ATOP) /\ (bv_unsigned sp <= S \/ S + 7176 <= ATOP)
                         /\ (bv_unsigned sp <= dst \/ dst + 112 <= ATOP) /\ (dst + 112 <= src \/ src + 112 <= dst)
                         /\ (dst + 112 <= S \/ S + 7176 <= dst))) by exact (conj SRCB (conj SB (conj DSTB (conj DJ1 DJ2)))).
    clear SRCB SB DSTB DJ1 DJ2.
    assert (ZSh : hide (rw_cells psegs m src (zs_cells z0 S AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook opq z1))) by exact ZS.
    assert (ISh : hide (rw_cells psegs m S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5))) by exact IS.
    assert (DSTh : hide (rw_cells psegs m dst [CB 112 dj])) by exact DST.
    clear ZS IS DST.
    pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    unfold zliftD. apply implM_getD'. unfold Api14.inflateCopy14_m.
    apply implM_prefix'.
    (* zlib 1.4 prologue: the frame, six saves *)
    (* zlib 1.4 (plain): beqz a0 (dst) comes first; then the 64-byte frame, seven saves *)
    zstep. bf Bd.
    zstep. carve_frame 64%nat ST. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* the region cells at the current memory, across the six saves; then field by field *)
    (* (r2: each transport opens only the disjunction it reads; tauto over the context cost 95 s) *)
    match goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (ZS : rw_cells psegs mm src (zs_cells z0 S AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook opq z1))
        by (unfold hide in DISJ; destruct DISJ as (SRCB & _);
            eapply rw_cells_transport_n; [apply zs_cells_size| exact ZSh| exact MU| exact WM| cbn; lia]);
      assert (IS : rw_cells psegs mm S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5))
        by (unfold hide in DISJ; destruct DISJ as (_ & SB & _);
            eapply rw_cells_transport_n; [apply is_cells_size| exact ISh| exact MU| exact WM| cbn; lia]);
      assert (DST : rw_cells psegs mm dst [CB 112 dj])
        by (unfold hide in DISJ; destruct DISJ as (_ & _ & DSTB & _);
            eapply rw_cells_transport_n; [reflexivity| exact DSTh| exact MU| exact WM| cbn; lia])
    end.
    pose proof ZS as ZS1. pose proof IS as IS1.
    apply zs_cells_split in ZS1. destruct ZS1 as (Z0 & ZST & ZZA & ZZF & ZOP & Z1).
    apply is_cells_split in IS1. destruct IS1 as (ISTRM & IMODE & IB1 & IWB & IB2 & IWH & IB2' & IWIN & IB3 & ILC & IDC & IB4 & INX & IB5).
    clear IB5.
    (*        (3), the original: li a2,-2 ; beqz a1 (src) ; ld a3 = zalloc ; beqz ; ld a4 = zfree ; beqz ;
       ld s1 = state ; beqz ; ld a4 = S->strm ; bne src (not taken) *)
    zstep. zstep. bf B0. zstep. zstep. bf B2. zstep. zstep. bf B3.
    zstep. zstep. bf B4. zstep. zstep. bf B6.
    (* lw a4 = mode ; lui ; add ; addw (mode - 16180) ; li 31 ; bltu *)
    zstep. rewrite (Stdio_pure.sx32_small mode) by lia.
    zstep. zstep. zstep. zstep. zstep.
    rewrite ?(swrap_mode80 mode) by lia. rewrite ?(mode_gtu80 mode) by lia.
    apply evt_done.
    destruct (Inflate.inflateStateCheck s) eqn:CHK.
    - (* P0: the mode check fails: Z_STREAM_ERROR, nothing allocated *)
        exact (copy_P0 d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m0 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 WINP DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH HWIN LDh AL ZSB ISB ASPq DSB DISJ ZSh ISh DSTh MU WM ST junk FR0 ZS IS DST Z0 ZST ZZA ZZF ZOP Z1 ISTRM IMODE IB1 IWB IB2 IWH IB2' IWIN IB3 ILC IDC IB4 INX CHK).
    - (* the mode check passes *)
        exact (copy_pass d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m0 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 WINP DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH HWIN LDh AL ZSB ISB ASPq DSB DISJ ZSh ISh DSTh MU WM ST junk FR0 ZS IS DST Z0 ZST ZZA ZZF ZOP Z1 ISTRM IMODE IB1 IWB IB2 IWH IB2' IWIN IB3 ILC IDC IB4 INX CHK).
  Qed.

  (*        (5): the patched text's `copy_walkP_proof : copy_walkP` (the laid layer-1 statement, derived from
     copy_walkP23) stood here (24 lines). LEFT OUT: copy_walkP has no premise on lencode / distcode, and the original
     code's walk is proved only under copy_walkP23's new premise. *)
End P.

(** ** Layer 1 from malloc's and free's contracts (assembly discharges them, as for HookUProof) *)
Section Discharge.
  Context {rc : runConstT}.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis FREE : rfree_stmt.

  Theorem copy_walkP23_ok : copy_walkP23.
  Proof.
    apply copy_walkP23_proof.
    - exact HookRawPProof.zalloc_hook_denied_ok.
    - exact (HookRawPProof.zalloc_hook_granted_ok MALLOC).
    - exact (HookRawPProof.zfree_hook_raw_ok FREE).
  Qed.

  (*        (5): the patched text's `copy_walkP_ok : copy_walkP` stood here (7 lines). LEFT OUT with copy_walkP_proof. *)
End Discharge.
