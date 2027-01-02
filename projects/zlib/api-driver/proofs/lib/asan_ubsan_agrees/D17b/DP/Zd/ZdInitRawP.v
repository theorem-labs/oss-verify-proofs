(*         (Part D, ZD_P_SMALLS,           ): deflateInit2_ on the set-16 PLAIN image, LAYER A, the twin of
   DU/Zd/ZdInitRawU (            's): the body of deflateInit2_ as raw walks, segment by segment, each ending in a
   continuation at the next call (the five zalloc calls through strm->zalloc, deflateEnd, the tail jump to
   deflateReset). The plain build's differences: an 80-byte frame (ra, s0 .. s7 at sp - 72 .. sp - 8, sp - 80 unused);
   no alignment or pointer-overflow traps; the registers across the calls are s0 = strm, s1 = s, s2 = strategy,
   s3 = level, s4 = s + 5888, s5 = wrap, s6 = windowBits as given after its wrapper bits (8 stays 8: w_bits = 9 is
   computed after the state's zalloc), s7 = memLevel. Offsets: the parameter tail + 0xf4, the state's zalloc + 0x150,
   window / prev / head / pending_buf + 0x1ec / + 0x208 / + 0x224 / + 0x248, the failure tail + 0x2d0, deflateEnd's
   return + 0x2f0, the epilogue + 0x2f4. Memory and registers only; the model is layer C. Addresses through AddrP
   only. NEW.

   zlib 1.4 (                 ; read in the 1.4 plain ELF, deflateInit2_ at crc32_z+0x2b8 .. crc32_z+0x5ec,
                              ; the offsets of the header above are set 16's). STATEMENT CHANGES, each a 1.4 code
   fact:
   - the frame's tenth slot is written: s8 is saved at sp - 80 (`sd s8,0(sp)`) and restored by both epilogues, so
     [di_frame] names ten registers and has no unwritten bytes; the prologue is 12 steps, the epilogue (+ 0x308) 12;
   - the state is 5968 bytes with high_water at 5952 (di_pieces / di_x follow DU/Zd/ZdInitRawU0 / U1's 1.4 cut);
   - 1.4 zeroes the fresh block before the setup stores: `memset(s + 8, 0, 5960)` (+ 0x17c .. + 0x18c; the plain
     build skips the 8 bytes it is about to overwrite with strm), and does NOT store gzhead. Segment 1 is the pair
     [init2_seg1a] (+ 0x158 -> memset's entry, return address + 0x190) / [init2_seg1b] (+ 0x190 -> the window's
     zalloc call + 0x1fc); 1.3.1's [init2_seg1] is gone;
   - s6 is w_bits (9 for 8) from + 0x178 on (`li s6,9` before the memset; 1.3.1 computed it into a0 after). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.   (* the P build's address table: qualified names only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (* addr! : compound table addresses *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require InitMem.   (* rw_cells_recast *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import ZdInitCellP.   (* sl, sl_len *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.   (* image free: br_t / br_f *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdInitRawU.   (* image-free lemmas, imported by name *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.   (* rw_cells_app, for the     cut *)
Import ZdInitRawU(swrap_id32, negw_small, di_ok_facts, sllw_1, sllw_128, hshift_val, sllw_64,
  sx32_small, shl1_range, zx32_lbs, pbs_val, lbs_range, symend_val).
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdInitRawP () := KReplay.lz_vm "##@2I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z!sD/!sf24list!sF45Logic2eq!s`>3nat00C!tg<length!sF23Nat;of_num_uintK!sE16!u1%4uint01!sC27Decimal!sD%7!sD@;!sD@8!sD@:!sD@1C99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees3Lib4Step8rw_cellsC:!sqZ4D17b2DP5DPImg5psegsK!xQA2I!u-_5Cells4cell00K!spk5!u&B!w2a7InitMem?!w5'_recastC;!w<b2Zd:ZdInitRawP9di_piece!wH3!|S%3and01!tBg;!tB%CellP2slK!}O@1!sEA2I!tz<0!{e@2!sD@6!sD@4!tC84True00!v@s6sl_lenC!tA78eq_ind_r!t_3Peano2le!#5-33Nat3add!#6F<bool00C56Stdlib5Arith8!sw$Na!sf%lebK!sfA1!sf?6leb_le!y|82eq!xa4!v}/!|Xa!}j%8!|S%wf!#8B;3appC4!u8'Lists4List;firstn_all2!sc,!sG%7ListDef6!sJ%!sE;5skipn!}qr6sl_cat!u%79app_nil_r!vXf;!vX%bytes!suf:!su%size".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

(*     (        ,           ; PROOF-ONLY, no statement changed). The stepper sizes a store's target cell list, and every
   list it transports, by `cbn [cells_size csize Nat.add]` in unary nat. The state's list (di_pieces / di_x) holds two big
   runs (CB 2804, CB 2880: 5684 bytes), so every store into it, and every transport of it, cost ~15 s (Ltac profile:
   86 % of ZdInitRawHzU0 in that one cbn). Around a walk that stores, [r30_cut DS] cuts DS at the runs: the cells before
   them at S, the runs at S + 204 hidden from the stepper as [id], the cells after them at S + 5888, with a write set
   that leaves out the runs only; [r30_join DS] carries the runs over the walk's memory in one transport and joins the
   three parts back into DS, a plain list again. *)
Lemma r30_runs_size : forall x y, Z.of_nat (cells_size [CB 2804 x; CB 2880 y]) = 5684.
Proof. intros x y. reflexivity. Qed.

Lemma r30_cut3 : forall segs m A pre x y post n,
  Z.of_nat (cells_size pre) = n ->
  rw_cells segs m A (pre ++ CB 2804 x :: CB 2880 y :: post) ->
  rw_cells segs m A pre /\ rw_cells segs m (A + n) [CB 2804 x; CB 2880 y] /\ rw_cells segs m (A + n + 5684) post.
Proof.
  intros segs m A pre x y post n E H.
  apply (proj1 (Startup_kit.rw_cells_app segs m A pre _)) in H. destruct H as [H1 H]. rewrite E in H.
  change (CB 2804 x :: CB 2880 y :: post) with ([CB 2804 x; CB 2880 y] ++ post) in H.
  apply (proj1 (Startup_kit.rw_cells_app segs m (A + n) _ post)) in H. destruct H as [H2 H3].
  rewrite r30_runs_size in H3.
  split; [exact H1|]. split; [exact H2| exact H3].
Qed.

Lemma r30_join3 : forall segs m A pre x y post n,
  rw_cells segs m A pre -> rw_cells segs m (A + n) [CB 2804 x; CB 2880 y] -> rw_cells segs m (A + n + 5684) post ->
  Z.of_nat (cells_size pre) = n ->
  rw_cells segs m A (pre ++ CB 2804 x :: CB 2880 y :: post).
Proof.
  intros segs m A pre x y post n H1 H2 H3 E.
  apply (proj2 (Startup_kit.rw_cells_app segs m A pre _)). split; [exact H1|]. rewrite E.
  change (CB 2804 x :: CB 2880 y :: post) with ([CB 2804 x; CB 2880 y] ++ post).
  apply (proj2 (Startup_kit.rw_cells_app segs m (A + n) _ post)). split; [exact H2|].
  rewrite r30_runs_size. exact H3.
Qed.

Local Ltac r30_pre l :=
  lazymatch l with
  | CB 2804 _ :: _ => constr:(@nil cell)
  | ?c :: ?t => let p := r30_pre t in constr:(c :: p)
  end.
Local Ltac r30_rest l :=
  lazymatch l with
  | CB 2804 ?x :: CB 2880 ?y :: ?t => constr:((x, y, t))
  | _ :: ?t => r30_rest t
  end.
Local Ltac r30_cut H :=
  lazymatch type of H with rw_cells ?sg ?mm ?A ?l =>
    let pre := r30_pre l in
    let r := r30_rest l in
    lazymatch r with (?x, ?y, ?post) =>
      let n := eval vm_compute in (Z.of_nat (cells_size pre)) in
      let k := eval vm_compute in (n + 5684) in
      let HL := fresh "R30L" in let HM := fresh "R30M" in let HH := fresh "R30H" in
      let MU := fresh "R30MU" in let WM := fresh "R30WM" in
      change l with (pre ++ CB 2804 x :: CB 2880 y :: post) in H;
      destruct (r30_cut3 sg mm A pre x y post n ltac:(vm_compute; reflexivity) H) as (HL & HM & HH);
      clear H;
      replace (A + n + 5684) with (A + k) in HH by lia;
      change (rw_cells sg mm (A + n) [CB 2804 x; CB 2880 y]) with (id (rw_cells sg mm (A + n) [CB 2804 x; CB 2880 y])) in HM;
      pose proof (munch_refl [(0, A + n); (A + k, 2^64)] mm) as MU;
      pose proof (wmono_refl sg mm) as WM
    end
  end.
(* the parts are found by their types: the hidden runs (the only [id (rw_cells ..)]), the write set that leaves out the
   runs, a wmono from the cut's memory, the cells before (at A) and after (at A + k) at the walk's memory *)
Local Ltac r30_join H :=
  lazymatch goal with HM : id (rw_cells ?sg ?m0 (?A + ?n) [CB 2804 ?x; CB 2880 ?y]) |- _ =>
    let k := eval vm_compute in (n + 5684) in
    lazymatch goal with MU : munch [(0, A + n); (A + k, 2^64)] m0 ?mN |- _ =>
    lazymatch goal with WM : wmono sg m0 mN |- _ =>
    lazymatch goal with HL : rw_cells sg mN A _ |- _ =>
    lazymatch goal with HH : rw_cells sg mN (A + k) _ |- _ =>
      unfold id in HM;
      let M1 := fresh "R30M1" in
      pose proof (rw_cells_transport sg _ m0 mN (A + n) _ HM MU WM
                    ltac:(rewrite r30_runs_size; cbn [disjoint_from]; lia)) as M1;
      replace (A + k) with (A + n + 5684) in HH by lia;
      pose proof (r30_join3 sg mN A _ _ _ _ n HL M1 HH ltac:(vm_compute; reflexivity)) as H;
      cbn [app] in H;
      clear HL HM HH M1 MU
    end end end end
  end.

(** the z_stream as dsl.c's new_stream leaves it (= ZdStmtDP.fresh_zstream_cells) *)
Definition zs_fresh : list cell :=
  [CB 64 (repeat (Z_to_bv 8 0) 64); C8 (Z_to_bv 64 AddrP.f_fa_zalloc_hook); C8 (Z_to_bv 64 AddrP.f_fa_zfree_hook);
   C8 (Z_to_bv 64 0); CB 24 (repeat (Z_to_bv 8 0) 24)].
(** the same after deflateInit2_'s `strm->msg = Z_NULL` (+ 0x54), in the walker's split form: msg is its own cell *)
Definition zs_msg0 : list cell :=
  [CB 48 (firstn 48 (repeat (Z_to_bv 8 0) 64)); C8 (Z_to_bv 64 0); CB 8 (skipn 56 (repeat (Z_to_bv 8 0) 64));
   C8 (Z_to_bv 64 AddrP.f_fa_zalloc_hook); C8 (Z_to_bv 64 AddrP.f_fa_zfree_hook); C8 (Z_to_bv 64 0);
   CB 24 (repeat (Z_to_bv 8 0) 24)].

(** deflateInit2_'s frame (1.4): the ten saved registers from sp - 80 up; s8, the lowest, is the first argument (the
    place 1.3.1's unwritten bytes had) *)
Definition di_frame (s8 : word) (ra s0 s1 s2 s3 s4 s5 s6 s7 : word) : list cell :=
  [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(* ===================================================================== *)
(** ** Segment 0b: from the parameter checks' common tail (+ 0xf4) to the first zalloc call (+ 0x150) *)

(** at + 0xf4: a1 = the level after Z_DEFAULT_COMPRESSION -> 6, a3 = windowBits without its wrapper bits (di_wb),
    s5 = the wrapper (di_wrap), a7 = 1 unless the wrapper is zlib's (the "8 needs a zlib wrapper" test), a2 = method *)
Lemma init2_seg0b : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 a0 : word)
    (pv lv w ml st0 wr f : Z),
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 ->
  rw_cells psegs m pv zs_msg0 ->
  0 <= lv <= 9 -> 8 <= w <= 15 -> 1 <= ml <= 9 -> 0 <= st0 <= 4 -> (f = 0 \/ f = 1) -> (w = 8 -> f = 0) ->
  (forall (t1' a3' a7' : word),
     evt psegs Q
       (MS (mkR ra sp gp tp (Z_to_bv 64 pv) t1' t2 (Z_to_bv 64 pv) s1 (Z_to_bv 64 0) (Z_to_bv 64 1) (Z_to_bv 64 5968)
                a3' (Z_to_bv 64 ml) (Z_to_bv 64 st0) (Z_to_bv 64 AddrP.f_fa_zalloc_hook) a7'
                (Z_to_bv 64 st0) (Z_to_bv 64 lv) s4 (Z_to_bv 64 wr) (Z_to_bv 64 w) (Z_to_bv 64 ml)
                s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x154))) fc None m (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp (Z_to_bv 64 pv) t1 t2 s0 s1 a0 (Z_to_bv 64 lv) (Z_to_bv 64 8) (Z_to_bv 64 w) (Z_to_bv 64 ml)
             (Z_to_bv 64 st0) (Z_to_bv 64 AddrP.f_fa_zalloc_hook) (Z_to_bv 64 f) s2 s3 s4 (Z_to_bv 64 wr) s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0xf8))) fc None m (seg_rom psegs)).
Proof.
  intros until f. intros PV0 PVH PV8 ZH LR WR MR SR FR F8 K. unfold zs_msg0 in ZH.
  (* li t1,9 ; bltu 9,level ; li t1,8 ; bne method,8 *)
  zstep. zstep. br_f B0. try clear B0.
  zstep. zstep. br_f B1. try clear B1.
  (* addiw a2,ml,-10 ; li t1,-9 ; bltu: memLevel in [1, 9] *)
  zstep. rewrite swrap_id32 by lia. zstep. zstep. br_f B2. try clear B2.
  (* addiw a2,w,-16 ; li t1,-8 ; bltu: w in [8, 15] *)
  zstep. rewrite swrap_id32 by lia. zstep. zstep. br_f B3. try clear B3.
  (* addi a2,w,-8 ; seqz ; and a7 ; bnez: w = 8 needs the zlib wrapper *)
  zstep. zstep. zstep.
  destruct (Z.eq_dec w 8) as [W8|W8].
  - subst w. rewrite (F8 eq_refl). rewrite ?Z.land_0_r. zstep. br_f B4. try clear B4.
    (* mv s6 ; mv s7 ; mv s3 ; mv s2 ; mv s0 ; ld opaque ; lui ; addiw ; li a1,1 *)
    do 9 zstep. apply K.
  - replace (Z.b2z (w + -8 <? 1)) with 0 by (destruct (Z.ltb_spec (w + -8) 1); [lia|reflexivity]).
    rewrite Z.land_0_l. zstep. br_f B4. try clear B4.
    do 9 zstep. apply K.
Qed.

(* ===================================================================== *)
(** ** Segment 0: from the entry to the first zalloc call, on parameters deflateInit2_ accepts *)

(** the entry (prologue, version / stream_size / strm / hook checks, `strm->msg = Z_NULL`, level / windowBits /
    strategy) on to segment 0b, for every accepted parameter set. K gets the memory after the frame and msg stores *)
Lemma init2_seg0 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (lo pv level wb ml st0 : Z),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegs m pv zs_fresh -> 0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> (pv + 112 <= lo \/ bv_unsigned sp <= pv) ->
  -2^31 <= level < 2^31 -> -2^31 <= wb < 2^31 -> -2^31 <= ml < 2^31 -> -2^31 <= st0 < 2^31 ->
  di_bad level Z_DEFLATED wb ml st0 = false ->
  (forall (m1 : mem) (t1' a3' a7' : word),
     mem_inv psegs m1 -> stk psegs m1 lo (bv_unsigned sp + -80) ->
     rw_cells psegs m1 (bv_unsigned sp + -80) (di_frame s8 ra s0 s1 s2 s3 s4 s5 s6 s7) ->
     rw_cells psegs m1 pv zs_msg0 ->
     munch [(bv_unsigned sp + -80, bv_unsigned sp); (pv + 48, pv + 56)] m m1 -> wmono psegs m m1 ->
     evt psegs Q
       (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp (Z_to_bv 64 pv) t1' t2 (Z_to_bv 64 pv) s1
                (Z_to_bv 64 0) (Z_to_bv 64 1) (Z_to_bv 64 5968) a3' (Z_to_bv 64 ml) (Z_to_bv 64 st0)
                (Z_to_bv 64 AddrP.f_fa_zalloc_hook) a7'
                (Z_to_bv 64 st0) (Z_to_bv 64 (di_level level)) s4 (Z_to_bv 64 (di_wrap wb)) (Z_to_bv 64 (di_wb wb))
                (Z_to_bv 64 ml) s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x154))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 level) (Z_to_bv 64 8) (Z_to_bv 64 wb)
             (Z_to_bv 64 ml) (Z_to_bv 64 st0) (Z_to_bv 64 AddrP.d_lit_zlib_version) (Z_to_bv 64 112)
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateInit2_) fc None m (seg_rom psegs)).
Proof.
  intros until st0. intros MI ST LOSP ZS PV0 PVH PV8 PVS LR WR MR SR DB K.
  destruct (di_ok_facts _ _ _ _ DB) as (MLR & STR & DLR & DWR & W15 & W8).
  unfold di_frame in K. unfold zs_fresh in ZS. pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -80, bv_unsigned sp); (pv + 48, pv + 56)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  carve_frame 80%nat ST.
  (* prologue (1.4): addi sp ; ten sd ; mv t0,a0 *)
  do 12 zstep.
  (* li a0,-6 ; beqz version ; li t1,112 ; bne stream_size ; lbu ; li a7,'1' ; bne *)
  zstep. zstep. br_f B0. try clear B0.
  zstep. zstep. br_f B1. try clear B1.
  zstep. zstep. zstep. br_f B2. try clear B2.
  (* li a0,-2 ; beqz strm *)
  zstep. zstep. br_f B3. try clear B3.
  (* ld zalloc ; sd zero,48 (msg) ; beqz ; ld zfree ; beqz *)
  zstep. zstep. zstep. br_f B5. try clear B5.
  zstep. zstep. br_f B6. try clear B6.
  (* li a7,-1 ; beq level,-1 *)
  zstep. zstep.
  unfold di_level, di_wrap, di_wb in K, DLR, DWR, W8.
  destruct (Z.eq_dec level (-1)) as [L1|L1].
  - (* Z_DEFAULT_COMPRESSION: li a1,6 ; bgez wb *)
    br_t B7. try clear B7. zstep. zstep.
    rewrite (proj2 (Z.eqb_eq level Z_DEFAULT_COMPRESSION) L1) in K, DLR. cbv beta iota in K, DLR.
    destruct (Z_lt_le_dec wb 0) as [WN|WP].
    + (* wb < 0: raw deflate *)
      br_f B8. try clear B8.
      zstep. zstep. br_f B9. try clear B9.
      zstep. zstep. rewrite negw_small by lia.
      zstep. zstep. zstep. br_t B10. try clear B10.
      rewrite (proj2 (Z.ltb_lt wb 0) WN) in K, DWR, W8. cbv beta iota in K, DWR, W8.
      eapply (init2_seg0b Q _ F fc ra _ gp tp (Z_to_bv 64 0) _ t2 _ s1 s2 s3 s4 (Z_to_bv 64 0) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 _ pv 6 _ ml st0 0 1).
      all: try (exact ZS); try lia.
      intros t1' a3' a7'. exact (K _ t1' a3' a7' MI ST FR ZS MU WM).
    + br_t B8. try clear B8.
      zstep. zstep.
      destruct (Z_lt_le_dec 15 wb) as [WG|WL].
      * (* wb > 15: gzip *)
        br_f B9. try clear B9.
        zstep. rewrite swrap_id32 by lia.
        zstep. zstep. zstep. zstep. br_t B10. try clear B10.
        rewrite (proj2 (Z.ltb_ge wb 0) WP), (proj2 (Z.ltb_lt 15 wb) WG) in K, DWR, W8. cbv beta iota in K, DWR, W8.
        eapply (init2_seg0b Q _ F fc ra _ gp tp (Z_to_bv 64 0) _ t2 _ s1 s2 s3 s4 (Z_to_bv 64 0) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 _ pv 6 _ ml st0 2 1).
        all: try (exact ZS); try lia.
        intros t1' a3' a7'. exact (K _ t1' a3' a7' MI ST FR ZS MU WM).
      * (* 0 <= wb <= 15: zlib *)
        br_t B9. try clear B9.
        zstep. zstep. zstep. zstep. br_f B10. try clear B10.
        rewrite (proj2 (Z.ltb_ge wb 0) WP), (proj2 (Z.ltb_ge 15 wb) WL) in K, DWR, W8. cbv beta iota in K, DWR, W8.
        eapply (init2_seg0b Q _ F fc ra _ gp tp (Z_to_bv 64 0) _ t2 _ s1 s2 s3 s4 (Z_to_bv 64 0) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 _ pv 6 wb ml st0 1 0).
        all: try (exact ZS); try lia.
        intros t1' a3' a7'. exact (K _ t1' a3' a7' MI ST FR ZS MU WM).
  - br_f B7. try clear B7.
    rewrite (proj2 (Z.eqb_neq level Z_DEFAULT_COMPRESSION) L1) in K, DLR. cbv beta iota in K, DLR.
    zstep.
    destruct (Z_lt_le_dec wb 0) as [WN|WP].
    + br_t B8. try clear B8.
      zstep. zstep. br_f B9. try clear B9.
      zstep. zstep. rewrite negw_small by lia.
      zstep. zstep. zstep. br_t B10. try clear B10.
      rewrite (proj2 (Z.ltb_lt wb 0) WN) in K, DWR, W8. cbv beta iota in K, DWR, W8.
      eapply (init2_seg0b Q _ F fc ra _ gp tp (Z_to_bv 64 0) _ t2 _ s1 s2 s3 s4 (Z_to_bv 64 0) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 _ pv level _ ml st0 0 1).
      all: try (exact ZS); try lia.
      intros t1' a3' a7'. exact (K _ t1' a3' a7' MI ST FR ZS MU WM).
    + br_f B8. try clear B8.
      zstep. zstep.
      destruct (Z_lt_le_dec 15 wb) as [WG|WL].
      * br_f B9. try clear B9.
        zstep. rewrite swrap_id32 by lia.
        zstep. zstep. zstep. zstep. br_t B10. try clear B10.
        rewrite (proj2 (Z.ltb_ge wb 0) WP), (proj2 (Z.ltb_lt 15 wb) WG) in K, DWR, W8. cbv beta iota in K, DWR, W8.
        eapply (init2_seg0b Q _ F fc ra _ gp tp (Z_to_bv 64 0) _ t2 _ s1 s2 s3 s4 (Z_to_bv 64 0) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 _ pv level _ ml st0 2 1).
        all: try (exact ZS); try lia.
        intros t1' a3' a7'. exact (K _ t1' a3' a7' MI ST FR ZS MU WM).
      * br_t B9. try clear B9.
        zstep. zstep. zstep. zstep. br_f B10. try clear B10.
        rewrite (proj2 (Z.ltb_ge wb 0) WP), (proj2 (Z.ltb_ge 15 wb) WL) in K, DWR, W8. cbv beta iota in K, DWR, W8.
        eapply (init2_seg0b Q _ F fc ra _ gp tp (Z_to_bv 64 0) _ t2 _ s1 s2 s3 s4 (Z_to_bv 64 0) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 _ pv level wb ml st0 1 0).
        all: try (exact ZS); try lia.
        intros t1' a3' a7'. exact (K _ t1' a3' a7' MI ST FR ZS MU WM).
Qed.

(* ===================================================================== *)
(** ** The epilogue (+ 0x308): the ten saved registers back, the frame released, ret *)

Lemma init2_ret : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (ra' s0' s1' s2' s3' s4' s5' s6' s7' : word) (lo : Z) (s8' : word),
  stk psegs m lo (bv_unsigned sp + -80) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -80) (di_frame s8 ra s0 s1 s2 s3 s4 s5 s6 s7) ->
  evt psegs (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                               F (ret_pc ra) fc None m (seg_rom psegs) /\ stk psegs m lo (bv_unsigned sp))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5' s6'
             s7' s8' s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x308))) fc None m (seg_rom psegs)).
Proof.
  intros until s8'. intros ST LOSP FR. unfold di_frame in FR. pose proof (proj1 ST) as LO0.
  (* 1.4: ld ra s0 .. s8 ; addi sp ; ret *)
  do 12 zstep.
  apply evt_done. split; [reflexivity|].
  release_frame FR ST (bv_unsigned sp). exact ST.
Qed.

(* ===================================================================== *)
(** ** The state struct as the init writes it: its 5968 grant bytes cut at every field deflateInit2_ stores *)

(** the grant's bytes in 36 pieces (ZdInitRawU.di_pieces's text) *)
Definition di_pieces (b : list byte) : list cell :=
  [CB 8 (sl b 0 8); CB 4 (sl b 8 4); CB 4 (sl b 12 4); CB 8 (sl b 16 8); CB 8 (sl b 24 8); CB 16 (sl b 32 16);
   CB 4 (sl b 48 4); CB 4 (sl b 52 4); CB 8 (sl b 56 8); CB 8 (sl b 64 8); CB 1 (sl b 72 1); CB 7 (sl b 73 7);
   CB 4 (sl b 80 4); CB 4 (sl b 84 4); CB 4 (sl b 88 4); CB 4 (sl b 92 4); CB 8 (sl b 96 8); CB 8 (sl b 104 8);
   CB 8 (sl b 112 8); CB 8 (sl b 120 8); CB 4 (sl b 128 4); CB 4 (sl b 132 4); CB 4 (sl b 136 4); CB 4 (sl b 140 4);
   CB 4 (sl b 144 4); CB 48 (sl b 148 48); CB 4 (sl b 196 4); CB 4 (sl b 200 4);
   CB 2804 (sl b 204 2804); CB 2880 (sl b 3008 2880); CB 8 (sl b 5888 8); CB 4 (sl b 5896 4); CB 4 (sl b 5900 4); CB 4 (sl b 5904 4); CB 44 (sl b 5908 44);
   CB 8 (sl b 5952 8); CB 8 (sl b 5960 8)].
(* zlib 1.4 (                 ): the state is 5968 bytes and high_water sits at 5952: the run before it is 44 bytes
   (5908 .. 5952; bi_used at 5944 is inside it) and 8 bytes follow it (slid), as DU/Zd/ZdInitRawU0.di_pieces *)

(** ZdInitRawU's two slice lemmas, over ZdInitCellP.sl *)
Lemma firstn_add' : forall {A} n m (l : list A), firstn (n + m) l = firstn n l ++ firstn m (skipn n l).
Proof.
  induction n as [|n IH]; intros m l; [reflexivity|].
  destruct l as [|x l]; [destruct m; reflexivity|]. cbn. f_equal. apply IH.
Qed.

Lemma sl_cat : forall b o n o' k, o' = (o + n)%nat -> sl b o n ++ sl b o' k = sl b o (n + k).
Proof.
  intros b o n o' k ->. unfold sl. rewrite firstn_add'. f_equal. rewrite skipn_skipn.
  replace (n + o)%nat with (o + n)%nat by lia. reflexivity.
Qed.

Lemma di_pieces_split : forall (m : mem) S body, length body = 5968%nat ->
  rw_cells psegs m S [CB 5968 body] -> rw_cells psegs m S (di_pieces body).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdInitRawP ()) [] "#'Kbp%1p%2p%3p%4p%5p'2g0000S10g000SS11g0011S12Q!s%1g001VO1O1O1S13!s/%O1O1g002;Q10Q11Q!s>%S14O1pB1000g002]g003;Q14O1S15g003[S16g0045S17g004TS18Q14f0O2g0054S19g005SS1:g0060S1;g006NS1<g006lS1=g007JS1>g007hS1?!t^,O1S1@O3g008Fg009QS1Af3f2g00:^S1Bg00;>S1Cg00<HS1DQ1@f1!tG$=RS1EQ1CO1O3O4g00>2Q1Af4f3Q1BQ1CQ!sS%2O2Q!sN+S1Fg00?GS1Gf2O1f0g00@`S1HQ16Q17Q!uO$g00A;S1I!tS$BNS1Jg00BmS1KQ!s%9J!uA,L!s/'MO1S1NO3S1OO2Q1N!uY$CLS1P!t9/Q1If2Q1NQ1LO3S1QO2!s0&RQ!sO8!tD/N!tD,S!s\&T!sf+U!sfES!sf,V!to$S1W!ty&S1X!sfE!s%/V!x?/!sz%Y!sp&Z!sz+[!szQY!sz5\Q1VO3S1]O2!s0&^!szQ!s%;\!t:3!tB,_!s1,`!v{&a!w,+b!tME`!sf,c!s\&d!sf+e!sfEc!sf,f!vg&g!vq+h!uuQf!uU5i!sp&j!sz+k!szQi!sz5l!s?$J!}#%mO2!s5/n!t+<lO1S1oQ1MO3S1pO2!s0&q!t]No!tX3r!w-&s!w8+t!suEr!sf,u!s\&v!sf+w!sfEu!sf,x!s\&y!sf+z!sfEx!sf,{!s\&|!sf+}!sfE{!sf,~!xB%20!xL'21!xLQ~O!vp0O1S2!sp'3!sz+4!szP22!sz55!sp&6!sz+7!szQ5!sz58!sp&9!sz+:!szQ8!sz5;!wL%2<!wV'2=!szD2;!sf,>!s\&?!sf+@!sfE>!sf,A!s\&B!sf+C!sfEA!sf,D!s\&E!sf+F!sfED!sf,G!s\&H!sf+I!sfEG!sf,JQ1`O3S2KO2!s0&L!zNQ!s%~!s%?2!#=y'!s${S2M!vp&N!vz+O!vzEM!sf,P!s\&!#?''2!#?'D2P!sf,SQ!u}D!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%^2SO1!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$iS2TO3S2UO2Q!s0%V!$gM~!$gMk!s%~!s%~!s%~!s%~!s%~!s%02T!zmE!s$~!s$>S2W!sKE!s$~!s$~!s$KS2XQ2WO3S2YO2!s0&Z!#3189Q1:Q1;Q1>!s%'!%3L02[!$xt%\!$x~']!spE<Q1=!sp4^!$q6%_!$q@'`!spB<g00CgS2aQ2a!su4b!sk&c!su+d!suCQ2ag00DE!sr4e!sh&f!sr+g!srF!vM7hQ1_O3S2iO2!s0&j!spD1;g00Dc!sr4k!w7&l!wA+m!srE=!vJ7n!sf&o!sp+pg00EAS2qO2S2rO2S2sO2S2tO2S2uO2S2vO2S2wO2S2xO2S2yO2S2zO2S2{O2S2|O2S2}O2S2~O2S30O2S31O2S32O2S33O2S34O2S35O2S36O2S37O2S38O2S39O2S3:O2S3;O2S3<O2S3=O2S3>O2S3?O2S3@O2S3AO2S3BO2S3CO2S3DO2S3EO2g00E]S3Ff2Q1JQ1Ng00G4S3G!v3$@Q17g00GRS3Hg00GlS3I!sM%O2S3Jf0O2i201npB0120!sY$!%&1%g00HCS3Kg00HcS3Lf1!%<x%ICS3MO3Q3Hf2f1O2!%=j$S3NQ3H!sK%Q16Q3KQ3L!sG%Q3MO3S3O!sO%Q3OQ3Hf3f2!sa'g00Ic!s`%f1n20010!s#$12!s-%0i211m!tp$1!tv%S3P!ty&3NpB1!s>$1!s>$Qf0Q3JQ1@g00JFS3R!tW$MO2S3SO3i222H0pB2122!yG%f!wf$Tf1O6O4Q1HQ1RQ3EQ!vl%NQ1LQ!vg-Q3HQ3I!%<6%2S3Uf0O2!vX&3PQ!tK%UQ1@Q3SO3!t5&!t'0UQ3D!t'&S!t':S!t'&V!t'7V!t'?XQ3C!t'&VQ1N!t'7V!xg&W!t'7W!t'?[Q3B!t'&Y!t':Y!t'&X!t'7X!t'?^Q3A!t'&\Q1V!t'7\Q1VO2S3Y!t'7Y!t'?bQ3@!t'&`!w::`!w:&Z!t'7Z!t'?eQ3?!t'&c!t':c!t'&[!t'7[!t'?hQ3>!t'&f!w::f!w:&\!t'7\!t'?kQ3=!t'&i!t':i!t'&]!t'7]!t'?nQ3<!t'&!%=<'!t07!%=Y+2S3^!t57^!t5?qQ3;!t5&oQ1M!t07oQ1!~\$_!t'7_!t'?tQ3:!t'&r!xI:r!xI&`!t'7`!t'?wQ39!t'&u!t':u!t'&a!t'7a!t'?zQ38!t'&x!t':x!t'&b!t'7b!t'?}Q37!t'&{!t':{!t'&c!t'7c!t'>21Q36!t'&~!zS:~!zS&d!t'7d!t'?4Q35!t'%22!t'9!%?[$2S3e!t'7e!t'?7Q34!t'&5!t':5!t'&f!t'7f!t'?:Q33!t'&8!t':8!t'&g!t'7g!t'?=Q32!t'&;!x?9!%?v$2S3h!t'7h!t'?@Q31!t'&>!t':>!t'&i!t'7i!t'?CQ30!t'&A!t':A!t'&j!t'7j!t'?FQ2~!t'&D!t':D!t'&k!t'7k!t'?IQ2}!t'&G!t':G!t'&l!t'7l!t'?LQ2|!t'&JQ1`!t'7JQ1`O2S3m!t'7m!t'?OQ2{!t'&M!u0:M!u0&n!t'7n!t'?RQ2z!t'&P!t':P!t'&o!t'7o!t'?VQ2y!t'&SQ2T!t'7SQ2TO2S3p!t'7p!t'?ZQ2x!t'&XQ2W!t'7XQ2WO2S3q!t'7q!t'?]Q2w!t'&[!~]:[!~]&r!t'7r!t'?`Q2v!t'&^!w::^!w:&s!t'7s!t'?dQ2u!t'&b!t':b!t'&t!t'7t!t'?gQ2t!t'&e!t':e!t'&u!t'7u!t'?jQ2s!t'&hQ1_!t'7hQ1_O2S3v!t'7v!t'?mQ2r!t'&k!x?:k!x?&w!t'7w!t'?pQ2q!t'&n!t':n!t'&x!t'7x!t':g00J`O4!s$kg00K<S3y!%dt,NQ!%cL$!s7+LQ!%c2$!s7/T!s70NQ!%b+$!s7/Z!s70VQ!%`V$!sj/a!s73d!sj3g!s73j!s70!#FP%!%\d$!s<+MQ!%\?$!t$/s!s73v!s73y!s73|!tJ2!%YM$!s7/3!s736!s739!s{2!%VI$!s7/?!s73B!s73E!s73H!s70`Q!%Sf$!sH/N!s73!x,02TQ2U!s70WQ2Y!u13\!sj3_!s73c!s73f!s70_Q!#\\$!s{/l!s73oO!%kv,!s$kS3zO1eQ3yQ!%lg$!s3$GQ15Q2oQ15Q16Q15g00LHS3{!#]E%3!#Z,%3S3|Q!s</!%kt%3}!s<0!%kJ%3~!s<0!%jx%40!s<0!%j:%41!s<0!%iT%42!s<0!%hC%43!s<0!%gq%44!s<0!%gG%45!s<0!%fa%46!s<0!%e{-47!sA0!%e[%48!s<0!%dz%49!s<0!%dP%4:!s<0!%c~%4;!s<0!%cT%4<!s<0!%c&%4=!s</!%bD&4>!s<0!%a^%4?!s<0!%`x%4@!s<0!%`:%4A!s<0!%_h%4B!s<0!%_>%4C!s<0D!s<&D!s<0!%^B%4E!s<0!%]p%4F!s<0!%Zr%4G!s<0!%ZH%4H!s<0S!#v%$4I!s<0!#j>%4J!s<0!#ib%4K!s<0!#i-%4L!s<0!#hM%4M!s<0!#go%4N!s<0!#g;%4O!s<0!#f]%4Pf0!|yE!s$I!t-%f3!~I$4O1S4QO3O3i231lpB0123!}V%f2!}U+!ta&!}C+!}6+!}%+!|t+!|g+!|Z+!|M+!|@+!|3+!{~+!{l+!{_+!{R+!{E+!{8+!{'+!zv+!zi+!z\+!zO+!zB+!z5+!z$+!ys+!yf+!yY+!yL+!y?+!y2+!x}+!xp+!xc+!xV+!xI+!x<+4P!x?&!#k+$!s$kf0O3!wz/Q1I!#Aw$!#ei%NO2S4RO3S4S!x;~!x;~!x;~!x;V!};kf3!w}8h!w}$_Q4RO2S4TO3S4U!w}~!w}~!w}~!w}M!wti!wr:e!wr$LQ4TO2S4VO3S4W!wr~!wr~!wr~!wrD!wig!wg:b!wg'VO2S4XO3S4Y!wg~!wg~!wg~!wg;!w^e!w\:^!w\'XO2S4ZO3S4[!w\~!w\~!w\~!w\2!wSc!wQ:[!#>c%4ZO2S4\O3S4]!wQ~!wQ~!wQ~!wQ%!wHa!wF:XQ3IQ2WQ4\O2S4^O3S4_!wF~!wF~!wF{!w=_!w;:S!w;$TQ4^O2S4`O3S4a!w;~!w;~!w;r!w2]!w0:P!#88&`O2S4bO3S4c!w0~!w0~!w0i!w#[!v}:M!v}'bO2S4dO3S4e!v}~!v}~!v}`!vtY!vr:J!vr$`Q4dO2S4fO3S4g!vr~!vr~!vrW!viW!vg:G!z['fO2S4hO3S4i!vg~!vg~!vgN!v^U!v\:D!v\'hO2S4jO3S4k!v\~!v\~!v\E!vSS!vQ:A!vQ'jO2S4lO3S4m!vQ~!vQ~!vQ<!vHQ!vF:>!vF'lO2S4nO3S4o!vF~!vF~!vF3!v=O!v;:;!v;'nO2S4pO3S4q!v;~!v;~!v;&!v2M!v0:8!#P1&pO2S4rO3S4s!v0~!v0|!v#K!u}:5!u}'rO2S4tO3S4u!u}~!u}s!utI!ur:2!ur'tO2S4vO3S4w!ur~!urj!uiG!ug91~!ug'vO2S4xO3S4y!ug~!uga!u^E!u\:{!#5B&xO2S4zO3S4{!u\~!u\X!uSC!uQ:x!uQ'zO2S4|O3S4}!uQ~!uQO!uHA!uF:u!uF'|O2S4~O3S50!uF~!uFF!u=?!u;:r!u;'~O2S51O3S5!$#E~!$#E<!u2=!u0:o!u0$MQ51O2S53O3S54!u0~!u04!u#;!t}:l!t}$!$<:%53O2S55O3S56!u&~!u&'!ty9!tw:i!#6f%55O2S57O3S58!tr}!ti7!tg:f!tg'7O2S59O3S5:!tgt!t^5!t\:c!|G&59O2S5;O3S5<!t\k!tS3!tQ:`!tQ';O2S5=O3S5>!tQb!tH1!tF:\!tF$VQ5=O2S5?O3S5@!tFY!t=/!t;:Y!xd'?O2S5AO3S5B!t;P!t2,!t0:V!t0'AO2S5CO3S5D!t0G!t#'!s}:S!wd'CO2S5EO3S5F!s}>!st%!sr:N!sr'EO2S5GO3S5H!sr5f0!sg<J!uZ'GO2S5IO3S5J!sg+f0!s\,g00LeQ14Q5If2!si$!$Me+f0Q5I!$MZ31@Q5I!$N_86!$D0$ME!sw%g00MdQ14Q1Jf2!ud$2O3e!u;&5!s:$e!uC&1OQ5HO3g00NBS5K!u9%1N!u9%Q3R!t_$JO2O6O!#78&1QQ5FO3Q!sT%NQ1LQ1SQ5E!sT'U!sT1TQ5D!sT+S!sT$VQ5C!sT'V!sT1WQ5B!sT+V!t,$YQ5A!sT'W!sT1ZQ5@!sT+Y!sT$\Q5?!sT'X!sT1]Q5>!sT+\!t,$`Q5=!sT'Y!sT1aQ5<!sT+`!u-$cQ5;!sT'Z!sT1dQ5:!sT+c!sT$fQ59!sT'[!sT1gQ58!sT+f!u-$iQ57!sT'\!sT1jQ56!sT+i!sT$lQ55!sT']!sT1mQ54!sT+!$p6+1oQ53!sY'^!sY1pQ52!sY+oQ1MQ1rQ51!sT'_!sT1sQ50!sT+r!ua$uQ4~!sT'`!sT1vQ4}!sT+u!sT$xQ4|!sT'a!sT1yQ4{!sT+x!sT${Q4z!sT'b!sT1|Q4y!sT+{!sT$~Q4x!sT'c!sT020Q4w!sT+~Q1NQ22Q4v!sT'd!sT13Q4u!sT'!$lH$25Q4t!sT'e!sT16Q4s!sT+5!sT$8Q4r!sT'f!sT19Q4q!sT+8!sT$;Q4p!sT'g!sT1<Q4o!sT+;Q1LQ2>Q4n!sT'h!sT1?Q4m!sT+>!sT$AQ4l!sT'i!sT1BQ4k!sT+A!sT$DQ4j!sT'j!sT1EQ4i!sT+!$S'$GQ4h!sT'k!sT1HQ4g!sT+G!sT$JQ4f!sT'l!sT1KQ4e!sT+JQ1`Q2MQ4d!sT'm!sT1NQ4c!sT+M!t&$PQ4b!sT'n!sT1QQ4a!sT+P!sT$SQ4`!sT'o!sT1UQ4_!sT+SQ2TQ2XQ4^!sT'p!sT1YQ4]!sT+XQ2WQ2[Q4\!sT'q!sT1\Q4[!sT+[!xh$^Q4Z!sT'r!sT1_Q4Y!sT+^!u-$bQ4X!sT's!sT1cQ4W!sT+b!sT$eQ4V!sT't!sT1fQ4U!sT+e!sT$hQ4T!sT'u!sT1iQ4S!sT+hQ1_Q2kQ4R!sT'v!sT1lQ2!zp,k!u\$!$ak$!sT%w!sT/f2Q4QO3g00OXS5L!%/d%!sr,o!sE$Q!s@$Q2!wq$!#;6'P6S5MQ3zO1Q5MQ1FO1S5N!#;0,M!$Y$'Q!s>%!tO$g00QE!sT$O2O9i241HpB0124i251L!s1$5i264body!s4$6i271S!s1$7!s+$1o").
Qed.

(** a branch the stepper may already have decided *)
Ltac bfo K := first [br_f K; try clear K | idtac].
Ltac bto K := first [br_t K; try clear K | idtac].

(* ===================================================================== *)
(** ** Segment 1: the state's zalloc returned (+ 0x154). NULL -> Z_MEM_ERROR; else s4 = s + 5888, w_bits (9 for 8),
    strm->state, the setup stores (strm, status, wrap, gzhead, w_size / w_bits / w_mask, hash_size / bits / mask /
    shift) and on to the window's zalloc (+ 0x1ec) *)

(** the z_stream after `strm->state = s` *)
Definition zs_st (S : Z) : list cell :=
  [CB 48 (firstn 48 (repeat (Z_to_bv 8 0) 64)); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 S);
   C8 (Z_to_bv 64 AddrP.f_fa_zalloc_hook); C8 (Z_to_bv 64 AddrP.f_fa_zfree_hook); C8 (Z_to_bv 64 0);
   CB 24 (repeat (Z_to_bv 8 0) 24)].

(** the struct once the setup stores are done (ZdInitRawU.di_x's text) *)
Definition di_x (b : list byte) (pv st wr wb9 ml : Z) (cPB cPBS cMT cWN cPR cHD cLV cSG cSB cLB cSE cHW : cell)
    : list cell :=
  [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 st); CB 4 (sl b 12 4); cPB; cPBS; CB 16 (sl b 32 16);
   C4 (Z_to_bv 64 wr); CB 4 (sl b 52 4); CB 8 (sl b 56 8) (* 1.4: gzhead is NOT stored; the block is zeroed *);
   CB 8 (sl b 64 8); cMT; CB 7 (sl b 73 7);
   C4 (Z_to_bv 64 (Z.shiftl 1 wb9)); C4 (Z_to_bv 64 wb9); C4 (Z_to_bv 64 (Z.shiftl 1 wb9 + -1)); CB 4 (sl b 92 4);
   cWN; CB 8 (sl b 104 8); cPR; cHD; CB 4 (sl b 128 4);
   C4 (Z_to_bv 64 (Z.shiftl 1 (ml + 7))); C4 (Z_to_bv 64 (ml + 7)); C4 (Z_to_bv 64 (Z.shiftl 1 (ml + 7) + -1));
   C4 (Z_to_bv 64 ((ml + 9) / 3)); CB 48 (sl b 148 48); cLV; cSG;
   CB 2804 (sl b 204 2804); CB 2880 (sl b 3008 2880); cSB;
   cLB; CB 4 (sl b 5900 4); cSE; CB 44 (sl b 5908 44); cHW; CB 8 (sl b 5960 8)].

(** the struct after the setup stores *)
Definition di_s1 (b : list byte) (pv wr wb9 ml : Z) : list cell :=
  di_x b pv 42 wr wb9 ml (CB 8 (sl b 16 8)) (CB 8 (sl b 24 8)) (CB 1 (sl b 72 1)) (CB 8 (sl b 96 8)) (CB 8 (sl b 112 8))
    (CB 8 (sl b 120 8)) (CB 4 (sl b 196 4)) (CB 4 (sl b 200 4)) (CB 8 (sl b 5888 8)) (CB 4 (sl b 5896 4))
    (CB 4 (sl b 5904 4)) (CB 8 (sl b 5952 8)).

(** NULL: s1 = 0, Z_MEM_ERROR (-4) through the epilogue *)
Lemma init2_seg1_null : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7 : word) (lo : Z) (fs8 : word),
  stk psegs m lo (bv_unsigned sp + -80) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -80) (di_frame fs8 fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
  evt psegs (fun ms' => ms' = MS (mkR fra sp gp tp t0 t1 t2 fs0 fs1 (Z_to_bv 64 (-4)) a1 a2 a3 a4 a5 a6 a7
                                        fs2 fs3 fs4 fs5 fs6 fs7 fs8 s9 s10 s11 t3 t4 t5 t6)
                               F (ret_pc fra) fc None m (seg_rom psegs) /\ stk psegs m lo (bv_unsigned sp))
    (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x158))) fc None m (seg_rom psegs)).
Proof.
  intros until fs8. intros ST LOSP FR.
  (* mv s1,a0 ; li a0,-4 ; beqz s1 (taken) *)
  zstep. zstep. zstep. bto B0.
  exact (init2_ret m F fc fra sp gp tp t0 t1 t2 fs0 fs1 _ a1 a2 a3 a4 a5 a6 a7 fs2 fs3 fs4 fs5 fs6 fs7 fs8 s9 s10 s11 t3 t4 t5 t6
           ra s0 _ s2 s3 s4 s5 s6 s7 lo s8 ST LOSP FR).
Qed.

(** granted (1.4): S = the grant + 32; w the windowBits as given (8 .. 15), wb9 = w_bits (9 for 8). + 0x158: mv
    s1,a0 ; li a0,-4 ; beqz s1 (not taken) ; li a0,23 ; slli ; li a1,8 ; add s4 ; bne s6,a1 ; [li s6,9] ; add a0,s1,8
    ; lui ; addw a2 = 5960 ; li a1,0 ; jal memset (return address + 0x190). No store. *)
Lemma init2_seg1a : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s4 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv S lv wr ml w wb9 st0 : Z),
  0 < S -> S + 2^13 <= 2^64 -> 8 <= w <= 15 -> wb9 = (if w =? 8 then 9 else w) ->
  evt psegs Q
    (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x190))) sp gp tp t0 t1 t2 (Z_to_bv 64 pv) (Z_to_bv 64 S)
             (Z_to_bv 64 (S + 8)) (Z_to_bv 64 0) (Z_to_bv 64 5960) a3 a4 a5 a6 a7
             (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 wr) (Z_to_bv 64 wb9) (Z_to_bv 64 ml)
             s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_memset) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 pv) s1 (Z_to_bv 64 S) a1 a2 a3 a4 a5 a6 a7
           (Z_to_bv 64 st0) (Z_to_bv 64 lv) s4 (Z_to_bv 64 wr) (Z_to_bv 64 w) (Z_to_bv 64 ml) s8 s9 s10 s11 t3 t4 t5 t6)
       F (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x158))) fc None m (seg_rom psegs)).
Proof.
  intros until st0. intros S0 SH WR WB9 K.
  (* mv s1,a0 ; li a0,-4 ; beqz s1 *)
  zstep. zstep. zstep. br_f B0. try clear B0.
  (* li a0,23 ; slli ; li a1,8 ; add s4 ; bne s6,a1 *)
  do 4 zstep. zstep.
  destruct (Z.eq_dec w 8) as [W8|W8].
  - br_f B1. try clear B1.
    (* li s6,9 ; add a0,s1,8 ; lui ; addw ; li a1,0 ; jal memset *)
    zstep. do 5 zstep.
    assert (E9 : wb9 = 9) by (rewrite WB9, W8; reflexivity). rewrite E9 in K. exact K.
  - br_t B1. try clear B1.
    do 5 zstep.
    assert (EW : wb9 = w) by (rewrite WB9, (proj2 (Z.eqb_neq w 8) W8); reflexivity). rewrite EW in K. exact K.
Qed.

(** back from memset at + 0x190: strm->state, the setup stores (no gzhead store at 1.4) and on to the window's zalloc
    call at + 0x1fc. [body] is the block as the memset left it (any bytes: the walk only stores) *)
Lemma init2_seg1b : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7 : word) (lo pv S lv wr ml wb9 st0 : Z) (body : list byte) (fs8 : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -80) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -80) (di_frame fs8 fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < S -> S + 2^13 <= 2^64 -> S mod 8 = 0 ->
  (pv + 112 <= S \/ S + 5968 <= pv) -> (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (S + 5968 <= lo \/ bv_unsigned sp <= S) ->
  rw_cells psegs m pv zs_msg0 -> rw_cells psegs m S (di_pieces body) ->
  1 <= ml <= 9 -> 9 <= wb9 <= 15 ->
  (forall (m1 : mem) (a4' a5' : word),
     mem_inv psegs m1 -> stk psegs m1 lo (bv_unsigned sp + -80) ->
     rw_cells psegs m1 (bv_unsigned sp + -80) (di_frame fs8 fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
     rw_cells psegs m1 pv (zs_st S) -> rw_cells psegs m1 S (di_s1 body pv wr wb9 ml) ->
     munch [(pv + 56, pv + 64); (S, S + 5968)] m m1 -> wmono psegs m m1 ->
     evt psegs Q
       (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 0)
                (Z_to_bv 64 (Z.shiftl 1 wb9)) (Z_to_bv 64 2) (Z_to_bv 64 AddrP.f_fa_zalloc_hook) a4' a5' a6 a7
                (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 wr) (Z_to_bv 64 wb9) (Z_to_bv 64 ml)
                s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x1fc))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 pv) (Z_to_bv 64 S) a0 a1 a2 a3 a4 a5 a6 a7
           (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 wr) (Z_to_bv 64 wb9) (Z_to_bv 64 ml)
           s8 s9 s10 s11 t3 t4 t5 t6)
       F (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x190))) fc None m (seg_rom psegs)).
Proof.
  intros until fs8. intros MI ST LOSP FR PV0 PVH PV8 S0 SH S8 PS PVS SS ZS DS MLR WBR K.
  unfold zs_msg0 in ZS. unfold di_pieces in DS. unfold di_frame in FR, K. pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(pv + 56, pv + 64); (S, S + 5968)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  r30_cut DS.   (*      the walk below stores into the state *)
  (* sd s1,56(s0) ; li 1 ; the setup arithmetic ; sw w_bits / w_mask / hash_size / hash_bits ; li 42 ; sw hash_mask /
     hash_shift ; ld zalloc ; ld opaque ; sd strm ; sw status / wrap / w_size ; li a2,2 *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  r30_join DS.
  rewrite (sllw_1 wb9), (sllw_128 ml), (hshift_val ml) in * by lia.
  apply K; assumption.
Qed.

(* the definitions segments 2 .. 6 use (their lemmas are in ZdInitRaw2P) *)
Definition di_s2 (b : list byte) (pv wr wb9 ml W : Z) : list cell :=
  di_x b pv 42 wr wb9 ml (CB 8 (sl b 16 8)) (CB 8 (sl b 24 8)) (CB 1 (sl b 72 1)) (C8 (Z_to_bv 64 W)) (CB 8 (sl b 112 8))
    (CB 8 (sl b 120 8)) (CB 4 (sl b 196 4)) (CB 4 (sl b 200 4)) (CB 8 (sl b 5888 8)) (CB 4 (sl b 5896 4))
    (CB 4 (sl b 5904 4)) (CB 8 (sl b 5952 8)).

Definition di_s3 (b : list byte) (pv wr wb9 ml W P : Z) : list cell :=
  di_x b pv 42 wr wb9 ml (CB 8 (sl b 16 8)) (CB 8 (sl b 24 8)) (CB 1 (sl b 72 1)) (C8 (Z_to_bv 64 W)) (C8 (Z_to_bv 64 P))
    (CB 8 (sl b 120 8)) (CB 4 (sl b 196 4)) (CB 4 (sl b 200 4)) (CB 8 (sl b 5888 8)) (CB 4 (sl b 5896 4))
    (CB 4 (sl b 5904 4)) (CB 8 (sl b 5952 8)).

Definition di_s4 (b : list byte) (pv wr wb9 ml W P H : Z) : list cell :=
  di_x b pv 42 wr wb9 ml (CB 8 (sl b 16 8)) (CB 8 (sl b 24 8)) (CB 1 (sl b 72 1)) (C8 (Z_to_bv 64 W)) (C8 (Z_to_bv 64 P))
    (C8 (Z_to_bv 64 H)) (CB 4 (sl b 196 4)) (CB 4 (sl b 200 4)) (CB 8 (sl b 5888 8)) (C4 (Z_to_bv 64 (Z.shiftl 1 (ml + 6))))
    (CB 4 (sl b 5904 4)) (C8 (Z_to_bv 64 0)).

(** the struct once pending_buf / pending_buf_size are stored (status [st]: 42, or 666 after the failure store) *)
Definition di_s5 (b : list byte) (pv st wr wb9 ml W P H B : Z) : list cell :=
  di_x b pv st wr wb9 ml (C8 (Z_to_bv 64 B)) (C8 (Z_to_bv 64 (Z.shiftl 1 (ml + 6) * 4))) (CB 1 (sl b 72 1))
    (C8 (Z_to_bv 64 W)) (C8 (Z_to_bv 64 P)) (C8 (Z_to_bv 64 H)) (CB 4 (sl b 196 4)) (CB 4 (sl b 200 4))
    (CB 8 (sl b 5888 8)) (C4 (Z_to_bv 64 (Z.shiftl 1 (ml + 6)))) (CB 4 (sl b 5904 4)) (C8 (Z_to_bv 64 0)).

(** the struct deflateInit2_ hands to deflateReset *)
Definition di_ok (b : list byte) (pv wr wb9 ml lv st0 W P H B : Z) : list cell :=
  di_x b pv 42 wr wb9 ml (C8 (Z_to_bv 64 B)) (C8 (Z_to_bv 64 (Z.shiftl 1 (ml + 6) * 4))) (C1 (Z_to_bv 8 8))
    (C8 (Z_to_bv 64 W)) (C8 (Z_to_bv 64 P)) (C8 (Z_to_bv 64 H)) (C4 (Z_to_bv 64 lv)) (C4 (Z_to_bv 64 st0))
    (C8 (Z_to_bv 64 (B + Z.shiftl 1 (ml + 6)))) (C4 (Z_to_bv 64 (Z.shiftl 1 (ml + 6))))
    (C4 (Z_to_bv 64 ((Z.shiftl 1 (ml + 6) - 1) * 3))) (C8 (Z_to_bv 64 0)).

(** the z_stream after the failure tail's `strm->msg = ERR_MSG(Z_MEM_ERROR)` *)
Definition zs_fail (S : Z) : list cell :=
  [CB 48 (firstn 48 (repeat (Z_to_bv 8 0) 64)); C8 (Z_to_bv 64 AddrP.d_lit_zerr_insufficient_memory); C8 (Z_to_bv 64 S);
   C8 (Z_to_bv 64 AddrP.f_fa_zalloc_hook); C8 (Z_to_bv 64 AddrP.f_fa_zfree_hook); C8 (Z_to_bv 64 0);
   CB 24 (repeat (Z_to_bv 8 0) 24)].

