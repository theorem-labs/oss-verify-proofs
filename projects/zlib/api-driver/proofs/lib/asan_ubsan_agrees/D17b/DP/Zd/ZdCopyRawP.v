(* unit-d (Part D, deflateCopy P,           ): deflateCopy on the set-16 PLAIN image, LAYER A, the twin of                  
   the body of deflateCopy as raw walks, segment by segment, each ending at the next hook call. Memory and registers
   only; the model is layer C. Addresses through AddrP only. *)
(* zlib 1.4 (                  ,             's HAND-OFF ZdCopy-P       ): RE-WALKED, not ported. Read in the 1.4 plain
   ELF, deflateCopy at deflate_rle+0x10 .. deflate_rle+0x2f8 (744 bytes;                                     l.10528 - 10714); the twin of
   s2's DU/Zd/ZdCopyRawU (the 1.4 UBSan walk), the model row is Api14.deflateCopy14_m. What the plain 1.4 code does:
   - `dest == NULL` returns Z_STREAM_ERROR BEFORE the frame (+ 0x08 -> the ret at + 0x84); dest stays in a2;
   - an 80-byte frame (one unwritten slot at sp + 0, then s7 .. s0, ra: sd s7,8 .. sd ra,72);
   - the inline deflateStateCheck of the source; a bad source: `dest->state = 0` (+ 0x58), Z_STREAM_ERROR;
   - s5 = dest, s2 = source, s1 = the source's state (ss), s3 = 5968; the five allocations go through the SOURCE's
     z_stream (zalloc at source + 64, opaque at source + 80): the state (1, 5968) at + 0xc8; then s0 = ds, s4 = ds + 5888,
     memcpy(ds, ss, 5968); the window (w_size, 2) at + 0x100; prev (w_size, 2) at + 0x11c; head (hash_size, 2) at
     + 0x138; pending_buf (lit_bufsize, 4) at + 0x154; each returned pointer is stored into the copy before the next call;
   - a refused state allocation: `dest->state = 0`, Z_MEM_ERROR (+ 0x2c8); a refused array: the others are freed through
     the SOURCE's zfree (pending_buf + 0x268, head + 0x280, prev + 0x298, window + 0x2b0, each skipped when NULL), then
     the state (+ 0x2c4), then + 0x2c8. No deflateEnd(dest) call;
   - success (+ 0x17c, in DP/Zd/ZdCopyRaw2P): memcpy(dest, source, 112), dest->state, ds->strm, and the copies of the
     in-use runs only;
   - no alignment or pointer-overflow traps (the plain build).
   This text: the frame, segments 0 - 5 up to the failure exits, the frees and the two returns. NEW statements
   throughout (1.4 code facts); 1.3.1's dc_seg5_fail / dc_fail_ret (the deflateEnd call) and dc_tail are gone. The
   record [dcs] is U's 1.4 layout (DU/Zd/ZdCopyRawU), kept here as P's own copy. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import SymAddrR2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require SymR2P.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.   (* the P build's address table: qualified names only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (* addr! : compound table addresses *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.   (* image free: br_t / br_f *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdModelU.   (* image free *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRawU.   (* image-free names, imported by name *)
Import ZdRawU(dstatus_ok).
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdInitRawU.   (* image-free lemmas, imported by name *)
Import ZdInitRawU(sx32_small).
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import ZiCopyWalkP ZiCopyWalkPLem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.   (* rw_cells_app, for the     cut *)

(*     (             ,           ; PROOF-ONLY, no statement changed): the 5-part form of         's     cut
   (                                       ) for deflateCopy's state lists dc_cells, whose two big runs CB 2728 (+176)
   and CB 2880 (+3008) are NOT adjacent (the dyn_tree pointers sit between them). The stepper sizes each store's target
   list and every list it transports by `cbn [cells_size csize Nat.add]` in unary nat (zp2 profile: 99 % of the slow
   walks in mem_after_store). [r30d_cut H] cuts H into pre / [CB 2728 x] / mid / [CB 2880 y] / post, hides the two runs
   as [id], and poses a write set that leaves out exactly the runs; [r30d_join H A] carries the runs over the walk's
   memory in one transport each and joins the five parts back into H (base address A), a plain list again. *)
Lemma r30d_sz1 : forall x, Z.of_nat (cells_size [CB 2728 x]) = 2728.
Proof. intros x. reflexivity. Qed.
Lemma r30d_sz2 : forall y, Z.of_nat (cells_size [CB 2880 y]) = 2880.
Proof. intros y. reflexivity. Qed.

Lemma r30d_cut5 : forall segs m A pre x mid y post n1 n2,
  Z.of_nat (cells_size pre) = n1 -> Z.of_nat (cells_size mid) = n2 ->
  rw_cells segs m A (pre ++ CB 2728 x :: mid ++ CB 2880 y :: post) ->
  rw_cells segs m A pre /\ rw_cells segs m (A + n1) [CB 2728 x] /\ rw_cells segs m (A + n1 + 2728) mid /\
  rw_cells segs m (A + n1 + 2728 + n2) [CB 2880 y] /\ rw_cells segs m (A + n1 + 2728 + n2 + 2880) post.
Proof.
  intros segs m A pre x mid y post n1 n2 E1 E2 H.
  apply (proj1 (Startup_kit.rw_cells_app segs m A pre _)) in H. destruct H as [H1 H]. rewrite E1 in H.
  change (CB 2728 x :: mid ++ CB 2880 y :: post) with ([CB 2728 x] ++ (mid ++ CB 2880 y :: post)) in H.
  apply (proj1 (Startup_kit.rw_cells_app segs m (A + n1) _ _)) in H. destruct H as [H2 H]. rewrite r30d_sz1 in H.
  apply (proj1 (Startup_kit.rw_cells_app segs m (A + n1 + 2728) mid _)) in H. destruct H as [H3 H]. rewrite E2 in H.
  change (CB 2880 y :: post) with ([CB 2880 y] ++ post) in H.
  apply (proj1 (Startup_kit.rw_cells_app segs m (A + n1 + 2728 + n2) _ post)) in H. destruct H as [H4 H5].
  rewrite r30d_sz2 in H5.
  split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4| exact H5].
Qed.

Lemma r30d_join5 : forall segs m A pre x mid y post n1 n2,
  rw_cells segs m A pre -> rw_cells segs m (A + n1) [CB 2728 x] -> rw_cells segs m (A + n1 + 2728) mid ->
  rw_cells segs m (A + n1 + 2728 + n2) [CB 2880 y] -> rw_cells segs m (A + n1 + 2728 + n2 + 2880) post ->
  Z.of_nat (cells_size pre) = n1 -> Z.of_nat (cells_size mid) = n2 ->
  rw_cells segs m A (pre ++ CB 2728 x :: mid ++ CB 2880 y :: post).
Proof.
  intros segs m A pre x mid y post n1 n2 H1 H2 H3 H4 H5 E1 E2.
  apply (proj2 (Startup_kit.rw_cells_app segs m A pre _)). split; [exact H1|]. rewrite E1.
  change (CB 2728 x :: mid ++ CB 2880 y :: post) with ([CB 2728 x] ++ (mid ++ CB 2880 y :: post)).
  apply (proj2 (Startup_kit.rw_cells_app segs m (A + n1) _ _)). split; [exact H2|]. rewrite r30d_sz1.
  apply (proj2 (Startup_kit.rw_cells_app segs m (A + n1 + 2728) mid _)). split; [exact H3|]. rewrite E2.
  change (CB 2880 y :: post) with ([CB 2880 y] ++ post).
  apply (proj2 (Startup_kit.rw_cells_app segs m (A + n1 + 2728 + n2) _ post)). split; [exact H4|].
  rewrite r30d_sz2. exact H5.
Qed.

Local Ltac r30d_pre l :=
  lazymatch l with
  | CB 2728 _ :: _ => constr:(@nil cell)
  | ?c :: ?t => let p := r30d_pre t in constr:(c :: p)
  end.
Local Ltac r30d_from1 l :=
  lazymatch l with
  | CB 2728 ?x :: ?t => constr:((x, t))
  | _ :: ?t => r30d_from1 t
  end.
Local Ltac r30d_mid l :=
  lazymatch l with
  | CB 2880 _ :: _ => constr:(@nil cell)
  | ?c :: ?t => let p := r30d_mid t in constr:(c :: p)
  end.
Local Ltac r30d_from2 l :=
  lazymatch l with
  | CB 2880 ?y :: ?t => constr:((y, t))
  | _ :: ?t => r30d_from2 t
  end.
Local Ltac r30d_cut H :=
  lazymatch type of H with rw_cells ?sg ?mm ?A ?l =>
    let pre := r30d_pre l in
    let r1 := r30d_from1 l in
    lazymatch r1 with (?x, ?t1) =>
    let mid := r30d_mid t1 in
    let r2 := r30d_from2 t1 in
    lazymatch r2 with (?y, ?post) =>
      let n1 := eval vm_compute in (Z.of_nat (cells_size pre)) in
      let n2 := eval vm_compute in (Z.of_nat (cells_size mid)) in
      let b1 := eval vm_compute in (n1 + 2728) in
      let b2 := eval vm_compute in (n1 + 2728 + n2) in
      let b3 := eval vm_compute in (n1 + 2728 + n2 + 2880) in
      let HL := fresh "R30L" in let HX := fresh "R30X" in let HM := fresh "R30M" in
      let HY := fresh "R30Y" in let HH := fresh "R30H" in
      let MU := fresh "R30MU" in let WM := fresh "R30WM" in
      change l with (pre ++ CB 2728 x :: mid ++ CB 2880 y :: post) in H;
      destruct (r30d_cut5 sg mm A pre x mid y post n1 n2 ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) H)
        as (HL & HX & HM & HY & HH);
      clear H;
      replace (A + n1 + 2728) with (A + b1) in HM by lia;
      replace (A + n1 + 2728 + n2) with (A + b2) in HY by lia;
      replace (A + n1 + 2728 + n2 + 2880) with (A + b3) in HH by lia;
      change (rw_cells sg mm (A + n1) [CB 2728 x]) with (id (rw_cells sg mm (A + n1) [CB 2728 x])) in HX;
      change (rw_cells sg mm (A + b2) [CB 2880 y]) with (id (rw_cells sg mm (A + b2) [CB 2880 y])) in HY;
      pose proof (munch_refl [(0, A + n1); (A + b1, A + b2); (A + b3, 2^64)] mm) as MU;
      pose proof (wmono_refl sg mm) as WM
    end end
  end.
(* the parts are found by their types and the base address A: the two hidden runs (the only [id (rw_cells ..)] at
   A + n1 / A + b2), the write set that leaves out the runs, a wmono from the cut's memory, and the three visible parts
   at the walk's memory *)
Local Ltac r30d_join H A :=
  lazymatch goal with HX : id (rw_cells ?sg ?m0 (A + ?n1) [CB 2728 ?x]) |- _ =>
  lazymatch goal with HY : id (rw_cells sg m0 (A + ?b2) [CB 2880 ?y]) |- _ =>
    let b1 := eval vm_compute in (n1 + 2728) in
    let b3 := eval vm_compute in (b2 + 2880) in
    let n2 := eval vm_compute in (b2 - n1 - 2728) in
    lazymatch goal with MU : munch [(0, A + n1); (A + b1, A + b2); (A + b3, 2^64)] m0 ?mN |- _ =>
    lazymatch goal with WM : wmono sg m0 mN |- _ =>
    lazymatch goal with HL : rw_cells sg mN A _ |- _ =>
    lazymatch goal with HM : rw_cells sg mN (A + b1) _ |- _ =>
    lazymatch goal with HH : rw_cells sg mN (A + b3) _ |- _ =>
      unfold id in HX, HY;
      let X1 := fresh "R30X1" in let Y1 := fresh "R30Y1" in
      pose proof (rw_cells_transport sg _ m0 mN (A + n1) _ HX MU WM
                    ltac:(rewrite r30d_sz1; cbn [disjoint_from]; lia)) as X1;
      pose proof (rw_cells_transport sg _ m0 mN (A + b2) _ HY MU WM
                    ltac:(rewrite r30d_sz2; cbn [disjoint_from]; lia)) as Y1;
      replace (A + b1) with (A + n1 + 2728) in HM by lia;
      replace (A + b2) with (A + n1 + 2728 + n2) in Y1 by lia;
      replace (A + b3) with (A + n1 + 2728 + n2 + 2880) in HH by lia;
      pose proof (r30d_join5 sg mN A _ _ _ _ _ n1 n2 HL X1 HM Y1 HH ltac:(vm_compute; reflexivity)
                    ltac:(vm_compute; reflexivity)) as H;
      cbn [app] in H;
      clear HL HX HM HY HH X1 Y1 MU
    end end end end end
  end end.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

(** deflateCopy's frame (zlib 1.4, plain): 80 bytes at sp - 80: one unwritten slot, then s7 .. s0, ra (sd s7,8 .. sd ra,72) *)
Definition dc_frame (j : list byte) (ra s0 s1 s2 s3 s4 s5 s6 s7 : word) : list cell :=
  [CB 8 j; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** the deflate_state's 5968 bytes as 1.4's deflateCopy reads and writes them, source and copy alike: strm (0), status
    (8), pending_buf (16), pending_out (32), pending (40), w_size (80), window (96), prev (112), head (120), hash_size
    (132), strstart (172), the three descriptors' dyn_tree (2904, 2928, 2952), sym_buf (5888), lit_bufsize (5896),
    sym_next (5900), insert (5932), high_water (5952), slid (5960), and the byte runs between them (cut at 3008: a nat
    literal of 5000 or more is not reduced by the stepper's size arithmetic). The same layout as DU/Zd/ZdCopyRawU. *)
Record dcs : Type := DCS {
  c_strm : Z; c_st : Z; c_b1 : list byte; c_pb : Z; c_b2 : list byte; c_po : Z; c_pn : Z; c_b3 : list byte; c_ws : Z;
  c_b4 : list byte; c_win : Z; c_b5 : list byte; c_prv : Z; c_hd : Z; c_b6 : list byte; c_hs : Z; c_b6a : list byte;
  c_ss : Z; c_b7 : list byte; c_ld : Z; c_b8 : list byte; c_dd : Z; c_b9 : list byte; c_bd : Z; c_b10 : list byte;
  c_b11 : list byte; c_sb : Z; c_lb : Z; c_sn : Z; c_b12 : list byte; c_ins : Z; c_b13 : list byte; c_hw : Z;
  c_sl : Z; c_b14 : list byte }.

Definition dc_cells (c : dcs) : list cell :=
  [C8 (Z_to_bv 64 (c_strm c)); C4 (Z_to_bv 64 (c_st c)); CB 4 (c_b1 c); C8 (Z_to_bv 64 (c_pb c)); CB 8 (c_b2 c);
   C8 (Z_to_bv 64 (c_po c)); C8 (Z_to_bv 64 (c_pn c)); CB 32 (c_b3 c); C4 (Z_to_bv 64 (c_ws c)); CB 12 (c_b4 c);
   C8 (Z_to_bv 64 (c_win c)); CB 8 (c_b5 c); C8 (Z_to_bv 64 (c_prv c)); C8 (Z_to_bv 64 (c_hd c)); CB 4 (c_b6 c);
   C4 (Z_to_bv 64 (c_hs c)); CB 36 (c_b6a c); C4 (Z_to_bv 64 (c_ss c)); CB 2728 (c_b7 c);
   C8 (Z_to_bv 64 (c_ld c)); CB 16 (c_b8 c); C8 (Z_to_bv 64 (c_dd c)); CB 16 (c_b9 c);
   C8 (Z_to_bv 64 (c_bd c)); CB 48 (c_b10 c); CB 2880 (c_b11 c); C8 (Z_to_bv 64 (c_sb c)); C4 (Z_to_bv 64 (c_lb c));
   C4 (Z_to_bv 64 (c_sn c)); CB 28 (c_b12 c); C4 (Z_to_bv 64 (c_ins c)); CB 16 (c_b13 c); C8 (Z_to_bv 64 (c_hw c));
   C4 (Z_to_bv 64 (c_sl c)); CB 4 (c_b14 c)].

Lemma dc_cells_size : forall c, cells_size (dc_cells c) = 5968%nat.
Proof. intros c. reflexivity. Qed.

(** the copy's record after deflateCopy's stores: strm, the four arrays, pending_out, sym_buf, the three dyn_tree *)
Definition dc_set (c : dcs) (strm pb po win prv hd ld dd bd sb : Z) : dcs :=
  DCS strm (c_st c) (c_b1 c) pb (c_b2 c) po (c_pn c) (c_b3 c) (c_ws c) (c_b4 c) win (c_b5 c) prv hd (c_b6 c) (c_hs c)
      (c_b6a c) (c_ss c) (c_b7 c) ld (c_b8 c) dd (c_b9 c) bd (c_b10 c) (c_b11 c) sb (c_lb c) (c_sn c) (c_b12 c)
      (c_ins c) (c_b13 c) (c_hw c) (c_sl c) (c_b14 c).

(** the copy's record with one array pointer replaced *)
Definition dc_win (c : dcs) (W : Z) : dcs :=
  dc_set c (c_strm c) (c_pb c) (c_po c) W (c_prv c) (c_hd c) (c_ld c) (c_dd c) (c_bd c) (c_sb c).
Definition dc_prv (c : dcs) (P : Z) : dcs :=
  dc_set c (c_strm c) (c_pb c) (c_po c) (c_win c) P (c_hd c) (c_ld c) (c_dd c) (c_bd c) (c_sb c).
Definition dc_hd (c : dcs) (H : Z) : dcs :=
  dc_set c (c_strm c) (c_pb c) (c_po c) (c_win c) (c_prv c) H (c_ld c) (c_dd c) (c_bd c) (c_sb c).
Definition dc_pbuf (c : dcs) (B : Z) : dcs :=
  dc_set c (c_strm c) B (c_po c) (c_win c) (c_prv c) (c_hd c) (c_ld c) (c_dd c) (c_bd c) (c_sb c).

Ltac dc_unfold H := unfold dc_cells, dc_win, dc_prv, dc_hd, dc_pbuf, dc_set in H;
  cbn [c_strm c_st c_b1 c_pb c_b2 c_po c_pn c_b3 c_ws c_b4 c_win c_b5 c_prv c_hd c_b6 c_hs c_b6a c_ss c_b7 c_ld c_b8
       c_dd c_b9 c_bd c_b10 c_b11 c_sb c_lb c_sn c_b12 c_ins c_b13 c_hw c_sl c_b14] in H.

Section A.
  Context {rc : runConstT}.

(* ===================================================================== *)
(** ** Segment 0: the entry to the state's zalloc (+ 0xc8, jalr a3): dest <> NULL (before the frame), the frame,
    deflateStateCheck on a valid source, then zalloc's arguments from the SOURCE (opaque, 1, 5968). Nothing of dest
    is touched. *)

Lemma dc_seg0 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv pd S st za zf opq : Z) (z0 z1 : list byte),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 80 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < pd -> pd + 2^8 <= 2^64 ->
  0 < S -> S + 2^13 <= 2^64 -> S mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (S + 5968 <= lo \/ bv_unsigned sp <= S) ->
  rw_cells psegs m pv (zs_cells z0 S za zf opq z1) -> 0 < za < 2^64 -> 0 < zf < 2^64 -> 0 <= opq < 2^64 ->
  rw_cells psegs m S [C8 (Z_to_bv 64 pv)] -> rw_cells psegs m (S + 8) [C4 (Z_to_bv 64 st)] -> dstatus_ok st ->
  (forall (m1 : mem) (j : list byte) (a4' a5' a6' : word),
     mem_inv psegs m1 -> stk psegs m1 lo (bv_unsigned sp + -80) ->
     rw_cells psegs m1 (bv_unsigned sp + -80) (dc_frame j ra s0 s1 s2 s3 s4 s5 s6 s7) ->
     munch [(bv_unsigned sp + -80, bv_unsigned sp)] m m1 -> wmono psegs m m1 ->
     evt psegs Q
       (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 s0 (Z_to_bv 64 S)
                (Z_to_bv 64 opq) (Z_to_bv 64 1) (Z_to_bv 64 5968) (Z_to_bv 64 za) a4' a5' a6' a7
                (Z_to_bv 64 pv) (Z_to_bv 64 5968) s4 (Z_to_bv 64 pd) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0xc8))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pd) (Z_to_bv 64 pv) a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateCopy) fc None m (seg_rom psegs)).
Proof.
  intros until z1. intros MI ST LOSP PV0 PVH PV8 PD0 PDH S0 SH S8 PVS SS ZS ZA ZF OPQ SST SSt SOK K.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -80, bv_unsigned sp)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  assert (STR : -2^31 <= st < 2^31) by (unfold dstatus_ok in SOK; cbn in SOK; lia).
  apply zs_cells_split in ZS. destruct ZS as (_ & ZST & ZZA & ZZF & ZOP & _).
  unfold dc_frame in K.
  carve_frame 80%nat ST.
  (* mv a2,a0 ; li a0,-2 ; beqz dest (before the frame) *)
  zstep. zstep. zstep. br_f B00. try clear B00.
  (* addi sp ; nine sd *)
  do 5 zstep.   (*       the ten steps as two sentences (2.1 s as one at load 134) *)
  do 5 zstep.
  (* beqz source ; ld zalloc ; beqz ; ld zfree ; beqz ; ld state ; beqz ; ld strm ; beq *)
  zstep. br_f B0. try clear B0.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  zstep. zstep. br_f B4. try clear B4.
  zstep. zstep. br_t B6. try clear B6.
  (* + 0x88: lw a4 = status *)
  zstep. rewrite (sx32_small st) by lia.
  match goal with |- evt _ _ (MS _ _ _ _ _ ?M0 _) =>
    assert (TAIL : forall a5' a6' : word,
      evt psegs Q
        (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 s0 (Z_to_bv 64 S) (Z_to_bv 64 (-2)) (Z_to_bv 64 pv)
                 (Z_to_bv 64 pd) (Z_to_bv 64 za) (Z_to_bv 64 st) a5' a6' a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0xac))) fc None M0 (seg_rom psegs)))
  end.
  { intros a5' a6'.
    (* + 0xac: mv s5,a2 ; mv s2,a1 ; ld a0 = opaque ; lui ; addw s3 = 5968 ; li a1,1 ; mv a2,s3 *)
    do 7 zstep.
    eapply K; eassumption. }
  unfold dstatus_ok in SOK. cbn [In] in SOK.
  destruct SOK as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; subst st.
  (* INIT 42: out of the bitmask's range; is 42 *)
  1: { zstep. zstep. zstep. br_t B7. try clear B7. zstep. zstep. br_t B8. try clear B8. apply TAIL. }
  (* FINISH 666: out of range; not 42; is 666; j *)
  7: { zstep. zstep. zstep. br_t B7. try clear B7. zstep. zstep. br_f B8. try clear B8.
       zstep. zstep. br_f B9. try clear B9. zstep. apply TAIL. }
  (* GZIP 57 .. BUSY 113: the rodata bitmask has the bit set *)
  all: zstep; zstep; zstep; br_f B7; try clear B7;
       zstep; zstep; zstep; zstep; zstep; br_f B8; try clear B8; apply TAIL.
Qed.

(* ===================================================================== *)
(** ** The epilogue (+ 0x5c): the nine saved registers back, sp + 80, ret *)

Lemma dc_ret : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (ra' s0' s1' s2' s3' s4' s5' s6' s7' : word) (lo : Z) (j : list byte),
  stk psegs m lo (bv_unsigned sp + -80) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -80) (dc_frame j ra s0 s1 s2 s3 s4 s5 s6 s7) ->
  evt psegs (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                               F (ret_pc ra) fc None m (seg_rom psegs) /\ stk psegs m lo (bv_unsigned sp))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5'
             s6' s7' s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x5c))) fc None m (seg_rom psegs)).
Proof.
  intros until j. intros ST LOSP FR. unfold dc_frame in FR. pose proof (proj1 ST) as LO0.
  (* nine ld ; addi sp ; ret *)
  do 11 zstep.
  apply evt_done. split; [reflexivity|].
  release_frame FR ST (bv_unsigned sp). exact ST.
Qed.

(* ===================================================================== *)
(** ** The failure return (+ 0x2c8): `dest->state = Z_NULL`, Z_MEM_ERROR, the epilogue. Reached from a refused state
    allocation and after the frees of a refused array allocation *)

Definition dc_fail_post (F : bvmap 5 word) (fc : bv 32)
    (fra sp gp tp t0 t1 t2 fs0 fs1 a1 a2 a3 a4 a5 a6 a7 fs2 fs3 fs4 fs5 fs6 fs7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pd : Z) (m : mem) (ms' : machine_state) : Prop :=
  exists m' : mem,
    ms' = MS (mkR fra sp gp tp t0 t1 t2 fs0 fs1 (Z_to_bv 64 (-4)) a1 a2 a3 a4 a5 a6 a7 fs2 fs3 fs4 fs5 fs6 fs7
                  s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc fra) fc None m' (seg_rom psegs)
    /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp)
    /\ rw_cells psegs m' (pd + 56) [C8 (Z_to_bv 64 0)]
    /\ munch [(pd + 56, pd + 64)] m m' /\ wmono psegs m m'.

Lemma dc_fail_ret : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7 dst : word) (lo pd : Z) (j : list byte),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -80) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -80) (dc_frame j fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
  0 < pd -> pd + 2^8 <= 2^64 -> pd mod 8 = 0 -> (pd + 112 <= lo \/ bv_unsigned sp <= pd) ->
  rw_cells psegs m (pd + 56) [C8 dst] ->
  evt psegs (dc_fail_post F fc fra sp gp tp t0 t1 t2 fs0 fs1 a1 a2 a3 a4 a5 a6 a7 fs2 fs3 fs4 fs5 fs6 fs7
               s8 s9 s10 s11 t3 t4 t5 t6 lo pd m)
    (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 (Z_to_bv 64 pd) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x2c8))) fc None m (seg_rom psegs)).
Proof.
  intros until j. intros MI ST LOSP FR PD0 PDH PD8 PDS DC. unfold dc_frame in FR.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(pd + 56, pd + 64)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* sd zero,56(s5) ; li a0,-4 ; j + 0x5c *)
  zstep. zstep. zstep.
  (* the epilogue: nine ld ; addi sp ; ret *)
  do 11 zstep.
  apply evt_done. unfold dc_fail_post. eexists.
  split; [reflexivity|].
  split; [eassumption|].
  split; [release_frame FR ST (bv_unsigned sp); exact ST|].
  split; [eassumption|]. split; eassumption.
Qed.

(* ===================================================================== *)
(** ** Segment 1: the state's zalloc returned (+ 0xcc). NULL: the failure return. Otherwise s0 = the copy, s4 = the
    copy + 5888, memcpy(ds, ss, 5968) (a2 = s3 = 5968), and the window's zalloc arguments from the source (opaque,
    w_size, 2) at + 0x100 (jalr a3) *)

Lemma dc_seg1_null : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7 dst : word) (lo pd : Z) (j : list byte),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -80) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -80) (dc_frame j fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
  0 < pd -> pd + 2^8 <= 2^64 -> pd mod 8 = 0 -> (pd + 112 <= lo \/ bv_unsigned sp <= pd) ->
  rw_cells psegs m (pd + 56) [C8 dst] ->
  evt psegs (dc_fail_post F fc fra sp gp tp t0 t1 t2 fs0 fs1 a1 a2 a3 a4 a5 a6 a7 fs2 fs3 fs4 fs5 fs6 fs7
               s8 s9 s10 s11 t3 t4 t5 t6 lo pd m)
    (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 (Z_to_bv 64 pd) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0xcc))) fc None m (seg_rom psegs)).
Proof.
  intros until j. intros MI ST LOSP FR PD0 PDH PD8 PDS DC.
  (* beqz a0 (taken) *)
  zstep. br_t B0. try clear B0.
  exact (dc_fail_ret m F fc ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s8 s9 s10 s11
           t3 t4 t5 t6 fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7 dst lo pd j MI ST LOSP FR PD0 PDH PD8 PDS DC).
Qed.

Lemma dc_seg1 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv pd S NS za zf opq : Z) (z0 z1 body : list byte) (c : dcs),
  mem_inv psegs m ->
  0 < pv -> pv + 2^8 <= 2^64 -> 0 < S -> S + 2^13 <= 2^64 -> 0 < NS -> NS + 2^13 <= 2^64 -> NS mod 8 = 0 ->
  (pv + 112 <= NS \/ NS + 5968 <= pv) -> (S + 5968 <= NS \/ NS + 5968 <= S) ->
  rw_cells psegs m pv (zs_cells z0 S za zf opq z1) -> 0 <= za < 2^64 -> 0 <= opq < 2^64 ->
  rw_cells psegs m S (dc_cells c) -> -2^31 <= c_ws c < 2^31 ->
  rw_cells psegs m NS [CB 5968 body] ->
  (forall (m1 : mem) (t0' t1' t2' a4' a5' a6' a7' t3' t4' t5' t6' : word),
     mem_inv psegs m1 ->
     rw_cells psegs m1 pv (zs_cells z0 S za zf opq z1) -> rw_cells psegs m1 S (dc_cells c) ->
     rw_cells psegs m1 NS (dc_cells c) ->
     munch [(NS, NS + 5968)] m m1 -> wmono psegs m m1 ->
     evt psegs Q
       (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0xf0))) sp gp tp t0' t1' t2'
                (Z_to_bv 64 NS) (Z_to_bv 64 S) (Z_to_bv 64 opq) (Z_to_bv 64 (c_ws c)) (Z_to_bv 64 2) (Z_to_bv 64 za)
                a4' a5' a6' a7' (Z_to_bv 64 pv) (Z_to_bv 64 5968) (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 pd)
                s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x100))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 S) (Z_to_bv 64 NS) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) (Z_to_bv 64 5968) s4 (Z_to_bv 64 pd) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0xcc))) fc None m (seg_rom psegs)).
Proof.
  intros until c. intros MI PV0 PVH S0 SH N0 NH N8 PVN SN ZV ZA OPQ SC WSR NB K.
  unfold zs_cells in ZV, K.
  assert (SCh : hide (rw_cells psegs m S (dc_cells c))) by exact SC. clear SC.
  assert (NBh : hide (rw_cells psegs m NS [CB 5968 body])) by exact NB. clear NB.
  (* beqz a0 *)
  zstep. br_f B0. try clear B0.
  (* mv s0,a0 ; li a0,23 ; sll ; add s4 ; mv a0,s0 ; mv a1,s1 ; mv a2,s3 ; jal memcpy *)
  do 8 zstep.
  unfold hide in SCh, NBh.
  eapply memcpy_Z with (D := NS) (Sr := S) (n := 5968) (src := cells_bytes (dc_cells c)) (junk := body);
    [lia | lia | lia | lia | lia | exact (rw_cells_bytes_at _ _ _ _ SCh)
    | rewrite cells_bytes_length by (eapply rw_cells_wf; exact SCh); rewrite dc_cells_size; reflexivity
    | exact NBh | lia | assumption | ].
  intros t0a t1a t2a a1a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a m2 MU2 WM2 MI2 DST2 SRC2.
  rewrite (ret_pc_even (symaddr ((SymR2P.s_deflateCopy + 0xf0)%Z))) by lia.
  (* the facts at m2: the copy as cells, the source and its z_stream kept *)
  assert (NC2 : rw_cells psegs m2 NS (dc_cells c))
    by (eapply recast_CB; [exact DST2 | eapply rw_cells_wf; exact SCh | reflexivity | rewrite dc_cells_size; reflexivity]).
  clear DST2.
  assert (ZV2 : rw_cells psegs m2 pv [CB 56 z0; C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf);
                                       C8 (Z_to_bv 64 opq); CB 24 z1])
    by (eapply rw_cells_transport_n with (n := 112); [reflexivity | exact ZV | exact MU2 | exact WM2 | cbn [disjoint_from]; lia]).
  assert (SC2 : hide (rw_cells psegs m2 S (dc_cells c)))
    by (unfold hide; eapply rw_cells_transport_n with (n := 5968);
        [rewrite dc_cells_size; reflexivity | exact SCh | exact MU2 | exact WM2 | cbn [disjoint_from]; lia]).
  assert (NC2k : hide (rw_cells psegs m2 NS (dc_cells c))) by exact NC2.
  clear SRC2 SCh NBh ZV MI.
  unfold dc_cells in NC2.
  (* + 0xf0: ld zalloc ; ld opaque ; lw w_size ; li a2,2 *)
  do 3 zstep. rewrite (sx32_small (c_ws c)) by lia.
  zstep.
  unfold hide in SC2, NC2k.
  apply K; assumption.
Qed.

(* ===================================================================== *)
(** ** Segments 2 - 4: the window / prev / head zallocs returned (a0 = W, P, H: NULL or a grant); each stores its pointer
    into the copy and calls the next zalloc through the SOURCE's hook (prev: w_size items; head: hash_size;
    pending_buf: lit_bufsize items of 4, read at s4 + 8 = the copy + 5896) *)

Lemma dc_seg2 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv S NS za zf opq W : Z) (z0 z1 : list byte) (c : dcs),
  mem_inv psegs m -> 0 < pv -> pv + 2^8 <= 2^64 -> 0 < NS -> NS + 2^13 <= 2^64 -> 0 <= W < 2^64 ->
  (pv + 112 <= NS \/ NS + 5968 <= pv) ->
  rw_cells psegs m pv (zs_cells z0 S za zf opq z1) -> 0 <= za < 2^64 -> 0 <= opq < 2^64 ->
  rw_cells psegs m NS (dc_cells c) -> -2^31 <= c_ws c < 2^31 ->
  (forall m1 : mem,
     rw_cells psegs m1 pv (zs_cells z0 S za zf opq z1) -> rw_cells psegs m1 NS (dc_cells (dc_win c W)) ->
     munch [(NS, NS + 5968)] m m1 -> wmono psegs m m1 -> mem_inv psegs m1 ->
     evt psegs Q
       (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 opq) (Z_to_bv 64 (c_ws c)) (Z_to_bv 64 2)
                (Z_to_bv 64 opq) (Z_to_bv 64 za) a5 a6 a7 (Z_to_bv 64 pv) s3 s4
                s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x11c))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 W) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x104))) fc None m (seg_rom psegs)).
Proof.
  intros until c. intros MI PV0 PVH N0 NH WR PVN ZV ZA OPQ NC WSR K.
  pose proof (munch_refl [(NS, NS + 5968)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold zs_cells in ZV, K. dc_unfold NC. dc_unfold K.
  (* ld zalloc ; ld opaque ; lw w_size ; sd window ; li a2,2 ; mv a0,a3 *)
  do 3 zstep. rewrite (sx32_small (c_ws c)) by lia.
  r30d_cut NC.   (*      5-part cut of the state lists around the walk *)
  do 3 zstep.
  r30d_join NC NS.
  apply K; assumption.
Qed.

Lemma dc_seg3 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv S NS za zf opq P : Z) (z0 z1 : list byte) (c : dcs),
  mem_inv psegs m -> 0 < pv -> pv + 2^8 <= 2^64 -> 0 < NS -> NS + 2^13 <= 2^64 -> 0 <= P < 2^64 ->
  (pv + 112 <= NS \/ NS + 5968 <= pv) ->
  rw_cells psegs m pv (zs_cells z0 S za zf opq z1) -> 0 <= za < 2^64 -> 0 <= opq < 2^64 ->
  rw_cells psegs m NS (dc_cells c) -> -2^31 <= c_hs c < 2^31 ->
  (forall m1 : mem,
     rw_cells psegs m1 pv (zs_cells z0 S za zf opq z1) -> rw_cells psegs m1 NS (dc_cells (dc_prv c P)) ->
     munch [(NS, NS + 5968)] m m1 -> wmono psegs m m1 -> mem_inv psegs m1 ->
     evt psegs Q
       (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 opq) (Z_to_bv 64 (c_hs c)) (Z_to_bv 64 2)
                (Z_to_bv 64 opq) (Z_to_bv 64 za) a5 a6 a7 (Z_to_bv 64 pv) s3 s4
                s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x138))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 P) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x120))) fc None m (seg_rom psegs)).
Proof.
  intros until c. intros MI PV0 PVH N0 NH PR PVN ZV ZA OPQ NC HSR K.
  pose proof (munch_refl [(NS, NS + 5968)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold zs_cells in ZV, K. dc_unfold NC. dc_unfold K.
  (* ld zalloc ; ld opaque ; lw hash_size ; sd prev ; li a2,2 ; mv a0,a3 *)
  do 3 zstep. rewrite (sx32_small (c_hs c)) by lia.
  r30d_cut NC.   (*      5-part cut of the state lists around the walk *)
  do 3 zstep.
  r30d_join NC NS.
  apply K; assumption.
Qed.

Lemma dc_seg4 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv S NS za zf opq H : Z) (z0 z1 : list byte) (c : dcs),
  mem_inv psegs m -> 0 < pv -> pv + 2^8 <= 2^64 -> 0 < NS -> NS + 2^13 <= 2^64 -> 0 <= H < 2^64 ->
  (pv + 112 <= NS \/ NS + 5968 <= pv) ->
  rw_cells psegs m pv (zs_cells z0 S za zf opq z1) -> 0 <= za < 2^64 -> 0 <= opq < 2^64 ->
  rw_cells psegs m NS (dc_cells c) -> -2^31 <= c_lb c < 2^31 ->
  (forall m1 : mem,
     rw_cells psegs m1 pv (zs_cells z0 S za zf opq z1) -> rw_cells psegs m1 NS (dc_cells (dc_hd c H)) ->
     munch [(NS, NS + 5968)] m m1 -> wmono psegs m m1 -> mem_inv psegs m1 ->
     evt psegs Q
       (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 opq) (Z_to_bv 64 (c_lb c)) (Z_to_bv 64 4)
                (Z_to_bv 64 opq) (Z_to_bv 64 za) a5 a6 a7 (Z_to_bv 64 pv) s3 (Z_to_bv 64 (NS + 5888))
                s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x154))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 H) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 (Z_to_bv 64 (NS + 5888)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x13c))) fc None m (seg_rom psegs)).
Proof.
  intros until c. intros MI PV0 PVH N0 NH HR PVN ZV ZA OPQ NC LBR K.
  pose proof (munch_refl [(NS, NS + 5968)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold zs_cells in ZV, K. dc_unfold NC. dc_unfold K.
  (* ld zalloc ; ld opaque ; lw lit_bufsize (s4 + 8) ; sd head ; li a2,4 ; mv a0,a3 *)
  do 3 zstep. rewrite (sx32_small (c_lb c)) by lia.
  r30d_cut NC.   (*      5-part cut of the state lists around the walk *)
  do 3 zstep.
  r30d_join NC NS.
  apply K; assumption.
Qed.

(* ===================================================================== *)
(** ** Segment 5, failure: the pending_buf zalloc returned (a0 = B); B is stored, and some array pointer is NULL: on
    to the frees at + 0x25c with a1 = B *)

Lemma dc_seg5_fail : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (NS B : Z) (c : dcs),
  mem_inv psegs m -> 0 < NS -> NS + 2^13 <= 2^64 -> 0 <= B < 2^64 ->
  0 <= c_win c < 2^64 -> 0 <= c_prv c < 2^64 -> 0 <= c_hd c < 2^64 ->
  (c_win c = 0 \/ c_prv c = 0 \/ c_hd c = 0 \/ B = 0) ->
  rw_cells psegs m NS (dc_cells c) ->
  (forall (m1 : mem) (a0' a2' : word),
     rw_cells psegs m1 NS (dc_cells (dc_pbuf c B)) ->
     munch [(NS, NS + 5968)] m m1 -> wmono psegs m m1 -> mem_inv psegs m1 ->
     evt psegs Q
       (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 a0' (Z_to_bv 64 B) a2' a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x25c))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 B) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x158))) fc None m (seg_rom psegs)).
Proof.
  intros until c. intros MI N0 NH BR WR PR HR NUL NC K.
  pose proof (munch_refl [(NS, NS + 5968)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  dc_unfold NC. dc_unfold K.
  (* ld window ; mv a1,a0 ; sd pending_buf ; beqz window *)
  r30d_cut NC.   (*      5-part cut of the state lists around the walk *)
  zstep. zstep. zstep. zstep.
  r30d_join NC NS.
  destruct (Z.eq_dec (c_win c) 0) as [W0|W0].
  { rewrite W0 in *. br_t B0. try clear B0. eapply K; eassumption. }
  br_f B0. try clear B0.
  (* ld prev ; beqz *)
  zstep. zstep.
  destruct (Z.eq_dec (c_prv c) 0) as [P0|P0].
  { rewrite P0 in *. br_t B1. try clear B1. eapply K; eassumption. }
  br_f B1. try clear B1.
  (* ld head ; beqz *)
  zstep. zstep.
  destruct (Z.eq_dec (c_hd c) 0) as [H0|H0].
  { rewrite H0 in *. br_t B2. try clear B2. eapply K; eassumption. }
  br_f B2. try clear B2.
  (* beqz pending_buf: B = 0 *)
  assert (B0 : B = 0) by lia. subst B.
  zstep. br_t B3. try clear B3. eapply K; eassumption.
Qed.

(* ===================================================================== *)
(** ** The frees of a refused array allocation (+ 0x25c .. + 0x2c4), each through the SOURCE's zfree (source + 72)
    with the source's opaque (source + 80), each skipped when its pointer is NULL: pending_buf (a1 = B, from segment
    5), head, prev, window (read from the copy), then the copy itself. Each lemma stops at its `jalr a2` or hands on
    to the next test; the three `_ret` lemmas are the `mv a0,s2` a returned free comes back to. *)

Lemma dc_free_b : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv S za zf opq B : Z) (z0 z1 : list byte),
  0 < pv -> pv + 2^8 <= 2^64 -> 0 <= B < 2^64 -> 0 <= zf < 2^64 -> 0 <= opq < 2^64 ->
  rw_cells psegs m pv (zs_cells z0 S za zf opq z1) ->
  (B = 0 ->
   evt psegs Q
     (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7
              (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x26c))) fc None m (seg_rom psegs))) ->
  (B <> 0 ->
   evt psegs Q
     (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 opq) (Z_to_bv 64 B) (Z_to_bv 64 zf) a3 a4 a5 a6 a7
              (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x268))) fc None m (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 B) a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x25c))) fc None m (seg_rom psegs)).
Proof.
  intros until z1. intros PV0 PVH BR ZF OPQ ZV K0 K1. unfold zs_cells in ZV.
  (* beqz a1 *)
  zstep.
  destruct (Z.eq_dec B 0) as [E|NE].
  - subst B. br_t B0. try clear B0. apply K0. reflexivity.
  - br_f B0. try clear B0.
    (* ld zfree ; ld opaque *)
    zstep. zstep. apply K1. exact NE.
Qed.

Lemma dc_free_h : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv S NS za zf opq : Z) (z0 z1 : list byte) (c : dcs),
  0 < pv -> pv + 2^8 <= 2^64 -> 0 < NS -> NS + 2^13 <= 2^64 -> 0 <= c_hd c < 2^64 -> 0 <= zf < 2^64 -> 0 <= opq < 2^64 ->
  rw_cells psegs m pv (zs_cells z0 S za zf opq z1) -> rw_cells psegs m NS (dc_cells c) ->
  (c_hd c = 0 ->
   evt psegs Q
     (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 pv) (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7
              (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x288))) fc None m (seg_rom psegs))) ->
  (c_hd c <> 0 ->
   evt psegs Q
     (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 opq) (Z_to_bv 64 (c_hd c)) (Z_to_bv 64 zf) a3 a4 a5 a6 a7
              (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x280))) fc None m (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 a0 a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x26c))) fc None m (seg_rom psegs)).
Proof.
  intros until c. intros PV0 PVH N0 NH HR ZF OPQ ZV NC K0 K1. unfold zs_cells in ZV. dc_unfold NC.
  (* ld a1 = head ; mv a0,s2 ; beqz a1 *)
  zstep. zstep. zstep.
  destruct (Z.eq_dec (c_hd c) 0) as [E|NE].
  - rewrite E in *. br_t B0. try clear B0. apply K0. reflexivity.
  - br_f B0. try clear B0.
    (* ld zfree ; ld opaque *)
    zstep. zstep. apply K1. exact NE.
Qed.

Lemma dc_free_h_ret : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (pv : Z),
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x288))) fc None m (seg_rom psegs)) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x284))) fc None m (seg_rom psegs)).
Proof. intros until pv. intros K. zstep. exact K. Qed.

Lemma dc_free_p : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv S NS za zf opq : Z) (z0 z1 : list byte) (c : dcs),
  0 < pv -> pv + 2^8 <= 2^64 -> 0 < NS -> NS + 2^13 <= 2^64 -> 0 <= c_prv c < 2^64 -> 0 <= zf < 2^64 -> 0 <= opq < 2^64 ->
  rw_cells psegs m pv (zs_cells z0 S za zf opq z1) -> rw_cells psegs m NS (dc_cells c) ->
  (c_prv c = 0 ->
   evt psegs Q
     (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 pv) (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7
              (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x2a0))) fc None m (seg_rom psegs))) ->
  (c_prv c <> 0 ->
   evt psegs Q
     (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 opq) (Z_to_bv 64 (c_prv c)) (Z_to_bv 64 zf) a3 a4 a5 a6 a7
              (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x298))) fc None m (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x288))) fc None m (seg_rom psegs)).
Proof.
  intros until c. intros PV0 PVH N0 NH PR ZF OPQ ZV NC K0 K1. unfold zs_cells in ZV. dc_unfold NC.
  (* ld a1 = prev ; beqz a1 *)
  zstep. zstep.
  destruct (Z.eq_dec (c_prv c) 0) as [E|NE].
  - rewrite E in *. br_t B0. try clear B0. apply K0. reflexivity.
  - br_f B0. try clear B0.
    (* ld zfree ; ld opaque *)
    zstep. zstep. apply K1. exact NE.
Qed.

Lemma dc_free_p_ret : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (pv : Z),
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x2a0))) fc None m (seg_rom psegs)) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x29c))) fc None m (seg_rom psegs)).
Proof. intros until pv. intros K. zstep. exact K. Qed.

Lemma dc_free_w : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv S NS za zf opq : Z) (z0 z1 : list byte) (c : dcs),
  0 < pv -> pv + 2^8 <= 2^64 -> 0 < NS -> NS + 2^13 <= 2^64 -> 0 <= c_win c < 2^64 -> 0 <= zf < 2^64 -> 0 <= opq < 2^64 ->
  rw_cells psegs m pv (zs_cells z0 S za zf opq z1) -> rw_cells psegs m NS (dc_cells c) ->
  (c_win c = 0 ->
   evt psegs Q
     (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 pv) (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7
              (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x2b8))) fc None m (seg_rom psegs))) ->
  (c_win c <> 0 ->
   evt psegs Q
     (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 opq) (Z_to_bv 64 (c_win c)) (Z_to_bv 64 zf) a3 a4 a5 a6 a7
              (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x2b0))) fc None m (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x2a0))) fc None m (seg_rom psegs)).
Proof.
  intros until c. intros PV0 PVH N0 NH WR ZF OPQ ZV NC K0 K1. unfold zs_cells in ZV. dc_unfold NC.
  (* ld a1 = window ; beqz a1 *)
  zstep. zstep.
  destruct (Z.eq_dec (c_win c) 0) as [E|NE].
  - rewrite E in *. br_t B0. try clear B0. apply K0. reflexivity.
  - br_f B0. try clear B0.
    (* ld zfree ; ld opaque *)
    zstep. zstep. apply K1. exact NE.
Qed.

Lemma dc_free_w_ret : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (pv : Z),
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x2b8))) fc None m (seg_rom psegs)) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x2b4))) fc None m (seg_rom psegs)).
Proof. intros until pv. intros K. zstep. exact K. Qed.

(** the copy itself: zfree(opaque, ds) at + 0x2c4; its return is + 0x2c8 (dc_fail_ret) *)
Lemma dc_free_s : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv S NS za zf opq : Z) (z0 z1 : list byte),
  0 < pv -> pv + 2^8 <= 2^64 -> 0 <= zf < 2^64 -> 0 <= opq < 2^64 ->
  rw_cells psegs m pv (zs_cells z0 S za zf opq z1) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 opq) (Z_to_bv 64 NS) (Z_to_bv 64 zf) a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x2c4))) fc None m (seg_rom psegs)) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x2b8))) fc None m (seg_rom psegs)).
Proof.
  intros until z1. intros PV0 PVH ZF OPQ ZV K. unfold zs_cells in ZV.
  (* ld zfree ; ld opaque ; mv a1,s0 *)
  zstep. zstep. zstep. exact K.
Qed.

End A.
