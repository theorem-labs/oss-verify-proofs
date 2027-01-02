(* mmap-port (C2p,            deflateInit2_ at a hook kind on the PLAIN image, mapped one to one from        's
   generic C2 files):        's recipe (                 with               , md5         ) run on the P fa file ZdInitRawP, its
   ranges located by content and its names converted by        's zdp_conv substitutions (                ).
          's comment follows as the U text. NEW. *)
(* (U)         (C2, deflateInit2_ at a hook kind;          ): ZdInitRawU's layer A segments generic in the hook kind: the
   z_stream's two hook pointers za / zf and the bytes deflateInit2_ never stores (j0: offsets 0 .. 64 but msg, j1: 88 ..
   112) are parameters, so one walk serves dsl.c's fresh stream (fa hooks, zeros) and compress2's (zcalloc / zcfree
   installed by segment 0's branch, junk). The segments after the hook checks (0b, 1 .. 5, the failure tail) with
   ZdInitRawU's bodies (                ); the hook-free pieces (di_frame, di_x .. di_ok, di_pieces, the arithmetic
   lemmas, init2_ret, init2_seg1_null, init2_seg6) are ZdInitRawU's own. Segment 0 (the entry and the hook checks) is
   per hook kind: ZdInitRawU's for fa, ZdInitRawZcP's install branch for zc. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.   (* the P build's address table: qualified names only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (* addr! : compound table addresses *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require InitMem.   (* rw_cells_recast *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import ZdInitCellP.   (* sl, sl_len *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import ZdInitRawP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdInitRawU.   (* image-free lemmas, imported by name, as ZdInitRawP *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.   (* rw_cells_app, for the     cut *)
Import ZdInitRawU(swrap_id32, negw_small, di_ok_facts, sllw_1, sllw_128, hshift_val, sllw_64,
  sx32_small, shl1_range, zx32_lbs, pbs_val, lbs_range, symend_val).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(*     (                       , FOR G08; PROOF-ONLY, no statement changed;         's DU method mirrored, its block
                                           word for word, as in my ZdInitRaw2P / ZdInitRaw2HzP; the DU twin's edit is
           's spec_HzU0): the stepper sizes a store's target cell list, and every list it transports, by
   `cbn [cells_size csize Nat.add]` in unary nat; the state's list (di_pieces) holds the two big runs (CB 2804 at S + 204,
   CB 2880 at S + 3008: 5684 bytes). Around the walk that stores, [r30_cut DS] hides the runs from the stepper; [r30_join DS]
   carries them over the walk's memory in one transport and joins DS back. *)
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

#[local] Abbreviation mem := (word -> option byte).

Section Hz.
Variables (za zf : Z) (j0 j1 : list byte).

(** the z_stream after deflateInit2_'s `strm->msg = Z_NULL` and its hook checks, in the walker's split form *)
Definition zs_msg0_hz : list cell :=
  [CB 48 (firstn 48 j0); C8 (Z_to_bv 64 0); CB 8 (skipn 56 j0);
   C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf); C8 (Z_to_bv 64 0); CB 24 j1].

(** the z_stream after `strm->state = s` *)
Definition zs_st_hz (S : Z) : list cell :=
  [CB 48 (firstn 48 j0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 S);
   C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf); C8 (Z_to_bv 64 0); CB 24 j1].

(** the z_stream after the failure tail's `strm->msg = ERR_MSG(Z_MEM_ERROR)` *)
Definition zs_fail_hz (S : Z) : list cell :=
  [CB 48 (firstn 48 j0); C8 (Z_to_bv 64 AddrP.d_lit_zerr_insufficient_memory); C8 (Z_to_bv 64 S);
   C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf); C8 (Z_to_bv 64 0); CB 24 j1].

Lemma init2_seg0b_hz : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 a0 : word)
    (pv lv w ml st0 wr f : Z),
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 ->
  rw_cells psegs m pv zs_msg0_hz ->
  0 <= lv <= 9 -> 8 <= w <= 15 -> 1 <= ml <= 9 -> 0 <= st0 <= 4 -> (f = 0 \/ f = 1) -> (w = 8 -> f = 0) ->
  (forall (t1' a3' a7' : word),
     evt psegs Q
       (MS (mkR ra sp gp tp (Z_to_bv 64 pv) t1' t2 (Z_to_bv 64 pv) s1 (Z_to_bv 64 0) (Z_to_bv 64 1) (Z_to_bv 64 5968)
                a3' (Z_to_bv 64 ml) (Z_to_bv 64 st0) (Z_to_bv 64 za) a7'
                (Z_to_bv 64 st0) (Z_to_bv 64 lv) s4 (Z_to_bv 64 wr) (Z_to_bv 64 w) (Z_to_bv 64 ml)
                s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x154))) fc None m (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp (Z_to_bv 64 pv) t1 t2 s0 s1 a0 (Z_to_bv 64 lv) (Z_to_bv 64 8) (Z_to_bv 64 w) (Z_to_bv 64 ml)
             (Z_to_bv 64 st0) (Z_to_bv 64 za) (Z_to_bv 64 f) s2 s3 s4 (Z_to_bv 64 wr) s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0xf8))) fc None m (seg_rom psegs)).
Proof.
  intros until f. intros PV0 PVH PV8 ZH LR WR MR SR FR F8 K. unfold zs_msg0_hz in ZH.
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


(* zlib 1.4 (                 ; STATEMENT CHANGES on 1.4 code facts, as DP/Zd/ZdInitRawP's): segment 1 is the pair
   around the memset of the fresh block. The first half (+ 0x158 -> memset's entry) reads no hook and is
   ZdInitRawP.init2_seg1a; the second half, generic in the hook kind, is [init2_seg1b_hz] here. 1.3.1's
   [init2_seg1_hz] is gone. The frame is [di_frame fs8 ..]; s6 is w_bits. *)
Lemma init2_seg1b_hz : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7 : word) (lo pv S lv wr ml wb9 st0 : Z) (body : list byte) (fs8 : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -80) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -80) (di_frame fs8 fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < S -> S + 2^13 <= 2^64 -> S mod 8 = 0 ->
  (pv + 112 <= S \/ S + 5968 <= pv) -> (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (S + 5968 <= lo \/ bv_unsigned sp <= S) ->
  rw_cells psegs m pv zs_msg0_hz -> rw_cells psegs m S (di_pieces body) ->
  1 <= ml <= 9 -> 9 <= wb9 <= 15 ->
  (forall (m1 : mem) (a4' a5' : word),
     mem_inv psegs m1 -> stk psegs m1 lo (bv_unsigned sp + -80) ->
     rw_cells psegs m1 (bv_unsigned sp + -80) (di_frame fs8 fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
     rw_cells psegs m1 pv (zs_st_hz S) -> rw_cells psegs m1 S (di_s1 body pv wr wb9 ml) ->
     munch [(pv + 56, pv + 64); (S, S + 5968)] m m1 -> wmono psegs m m1 ->
     evt psegs Q
       (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 0)
                (Z_to_bv 64 (Z.shiftl 1 wb9)) (Z_to_bv 64 2) (Z_to_bv 64 za) a4' a5' a6 a7
                (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 wr) (Z_to_bv 64 wb9) (Z_to_bv 64 ml)
                s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x1fc))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 pv) (Z_to_bv 64 S) a0 a1 a2 a3 a4 a5 a6 a7
           (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 wr) (Z_to_bv 64 wb9) (Z_to_bv 64 ml)
           s8 s9 s10 s11 t3 t4 t5 t6)
       F (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x190))) fc None m (seg_rom psegs)).
Proof.
  intros until fs8. intros MI ST LOSP FR PV0 PVH PV8 S0 SH S8 PS PVS SS ZS DS MLR WBR K.
  unfold zs_msg0_hz in ZS. unfold di_pieces in DS. unfold di_frame in FR, K. pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(pv + 56, pv + 64); (S, S + 5968)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  r30_cut DS.   (*      the walk below stores into the state *)
  (* sd s1,56(s0) ; the setup arithmetic and stores ; ld zalloc / opaque ; sd strm ; sw status / wrap / w_size ;
     li a2,2 *)
  do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep.
  do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. zstep.
  r30_join DS.
  rewrite (sllw_1 wb9), (sllw_128 ml), (hshift_val ml) in * by lia.
  apply K; assumption.
Qed.

End Hz.
