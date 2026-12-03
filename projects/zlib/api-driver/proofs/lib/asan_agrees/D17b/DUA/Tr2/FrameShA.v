(*                        for            (piece               , its word of       ;            ,    ,    ): D17b/DUA/Tr2/FrameShA.v =
   the r2 port of the 11-15 ASan D17b/DUA/FrameShA.v (       , md5         , replay 0), module ...D17b.DUA.Tr2.FrameShA.
   Relabelled by           's                     (nothing to map: the text names no program address) and             
   (D17b.AsanW -> D17b.DUA.Tr2.AsanW, 9 import lines and 57 qualified names).
   Kept, statements unchanged: the five laws frame_sh_a, frame_fixed_a, frame_blk_a, frame_hb_a, frame_geo_a and the generic
   lemma aclient_range_shadow.
   CUT: the five instance theorems frame_sh_AI_of, frame_fixed_AI_of, frame_blk_AI_of, frame_hb_AI_of, frame_geo_AI_of (11-15
   l.85-117). They are proofs over AInstanceF / ARepFrame / AHeapP, which the rows never need: the rows carry the laws as
   Section hypotheses, and the instance block is composition work (          ).
   Restated here, because their 11-15 modules (AInstanceF, ARepFrame) have no r2 twin: fk_hdr_same and fk_flags_same (11-15
   AsanW/AInstanceF.v l.53-56, the same names and bodies, over r2's ABase / AFake_iface) and shad_div (11-15
                     l.86-87, a two-line pure lemma,           ). An r2 AInstanceF twin's definitions are then convertible
   with these.
   Imports:       vocabulary only (Tr2/AsanW ABase, AImg, AFake_iface, AMalloc_iface; Spec/AsanEmbed; Lib). *)
(* the 11-15 header, kept:
( *           (ASan line, heap side;                 , option (b) for g-residue's EXT; notes frshfit, frsh2, frsh3): the heap
   predicate across the changes a J6A loop's callees make outside the client ranges, as laws of the heap interface that
   the ASan layer carries as Section hypotheses (as DUA/FrameFlagA.fake_flag_a and D6A/FrameA.fake_release_a), with
   their proofs for the instance (AsanW/AInstanceF.AHI_frame_sh / AHI_fixed through AI_of_E).
   - [frame_sh_a]: AI_frame's client writes, plus writes inside the fake region and inside its shadow, keep AHEAP when
     the fake stack's fixed bytes are as before: stack_size_log / needs_gc_ ([al_fake + 88, al_fake + 97),
     AInstanceF.fk_hdr_same) and every slot flag (AInstanceF.fk_flags_same). The heap's invariant reads nothing else
     there: not the 88 bytes of hint_position_, not the gap after needs_gc_, not the frames, not the region's shadow.
   - [frame_fixed_a]: two heaps over one block list agree on those bytes. So a callee whose contract carries AHEAP
     before and after (inflate_table's itb_mem) gives frame_sh_a's premise across it, and the premise composes
     (both parts are pointwise equalities).
   - [aclient_range_shadow]: the shadow of a stack range above ATOP is already a client range (aclient_range's third
     disjunct), so the callees' stack shadow needs no new law.
   - [frame_blk_a]: every block of the list lies apart from the header cells and the flag area
     ([al_fake + 88, al_fake + 36864)), so the arms' writes to heap blocks keep the fixed bytes (g-residue's FBLK).
   - [frame_geo_a]: the fake region's geometry, AFake_iface.afake_geom (g-residue's FGEO is its first conjuncts;
            's lz_contract6aF W5 is all of it).
   - [frame_hb_a]: a heap block lies apart from the whole fake region (       's W2: an input in a heap block).
   r3 (               W2 / W5): frame_geo_a gives all of afake_geom, not only its ablk / ATOP conjuncts; frame_hb_a
   NEW.
   r2 (g-residue       ): frame_blk_a and frame_geo_a NEW (FBLK / FGEO). FFIX is frame_fixed_a: it fixes the 9 header
   bytes and every slot flag; the flag area's last 16 bytes [al_fake + 36848, + 36864) hold no slot and are not fixed.
   r1 (g-residue        item 2): the premise is narrowed from [al_fake + 88, al_fake + 36864) to exactly the bytes AHEAP
   fixes; frame_fixed_a is NEW. r0 (21464bb1), r1 (a240b979) and r2 (b90b3221) were never handed over. * )
*)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AImg AFake_iface AMalloc_iface.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** the fake stack's fixed bytes (11-15                    l.53-56, restated: no r2 AInstanceF twin) *)
Definition fk_hdr_same (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout) (m m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.amem) : Prop :=
  forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L + 88 <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L + 97 -> m' (wa a) = m (wa a).
Definition fk_flags_same (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout) (m m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.amem) : Prop :=
  forall c pos, 0 <= c < OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FK_NCLS -> 0 <= pos < OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_nframes c ->
    m' (wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_flag L c pos)) = m (wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_flag L c pos)).

(** 11-15                   l.86-87, restated (            a pure lemma whose module has no r2 twin) *)
Lemma shad_div : forall a, shad a = a / 8 + ASHOFF.
Proof. intros. unfold shad. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. lia. Qed.

Section F. Context {rc : runConstT}.
  (** the law: client writes, and writes inside the fake region or its shadow, keep the heap when the fake stack's fixed
      bytes are as before *)
  Definition frame_sh_a (AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface) : Prop :=
    forall L RNG st LB (m m' : word -> option byte) (W : list ivl),
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m -> munch W m m' ->
      wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs m m' ->
      Forall (fun iv =>
                OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_range
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI) LB (ATOP + 4096) (fst iv) (snd iv - fst iv)
                \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L <= fst iv
                    /\ snd iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ)
                \/ (shad (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L) <= fst iv
                    /\ snd iv <= shad (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L)
                                 + shlen OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ)) W ->
      fk_hdr_same L m m' ->
      fk_flags_same L m m' ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m'.

  (** the companion law: two heaps over one block list agree on the fake stack's fixed bytes *)
  Definition frame_fixed_a (AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface) : Prop :=
    forall L RNG RNG' st st' LB (m m' : word -> option byte),
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG' st' LB m' ->
      fk_hdr_same L m m'
      /\ fk_flags_same L m m'.

  (** the blocks miss the fake stack's header cells and flag area *)
  Definition frame_blk_a (AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface) : Prop :=
    forall L RNG st LB (m : word -> option byte) b,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m -> In b LB ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size b
        <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L + 88
      \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L + 36864 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b.

  (** a heap block lies apart from the whole fake region *)
  Definition frame_hb_a (AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface) : Prop :=
    forall L RNG st LB (m : word -> option byte) p B n,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m ->
      In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) B n) LB ->
      B + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L
      \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ <= B.

  (** the fake region's place: its whole geometry (one ablk below ATOP, 4096-aligned, apart from the thread block and
      the dtls page) *)
  Definition frame_geo_a (AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface) : Prop :=
    forall L RNG st LB (m : word -> option byte),
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.afake_geom L.

  (** the shadow of a stack range above ATOP is a client range already *)
  Lemma aclient_range_shadow : forall (CI : list (Z * Z)) LB lo k,
      ATOP <= lo -> 0 <= k -> lo + 8 * k <= 2^47 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_range CI LB (ATOP + 4096) (shad lo) k.
  Proof.
    intros CI LB lo k H1 H2 H3.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_range,
           OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_app_range.
    right. right. left. rewrite shad_div.
    pose proof ATOP_al16 as A16. clear -H1 H2 H3 A16. change (2^47) with 140737488355328 in *.
    Z.div_mod_to_equations. lia.
  Qed.
End F.
