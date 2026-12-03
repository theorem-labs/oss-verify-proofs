(*              (          , C' gate:              /                 ): ZdInitRawU's layer A walks, part 3 of 5 (cut at a
   segment boundary for the 240 s cap); ZdInitRawU.v re-exports every name. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.   (* the build's address table: qualified names only, never Import *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (* addr! : compound table addresses *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require InitMem.   (* rw_cells_recast *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdInitCellU.   (* sl, sl_len *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdInitRawU0 ZdInitRawU1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.   (* rw_cells_app, for the     cut *)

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

(* ===================================================================== *)
(** ** Segments 2 - 4: the window / prev / head zallocs returned (W, P, H: NULL or the grant + 32); each stores its
    pointer and calls the next zalloc; segment 4 also stores lit_bufsize = 1 << (memLevel + 6) and high_water = 0 *)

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

Lemma sllw_64 : forall ml, 1 <= ml <= 9 -> bv_swrap 32 (64 ≪ (ml mod 32)) = Z.shiftl 1 (ml + 6).
Proof.
  intros ml H. assert (C : ml = 1 \/ ml = 2 \/ ml = 3 \/ ml = 4 \/ ml = 5 \/ ml = 6 \/ ml = 7 \/ ml = 8 \/ ml = 9) by lia.
  destruct C as [->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]; reflexivity.
Qed.

(** Common/Stdio_pure.sx32_small (that file's imports change this file's tactics, so not Required here) *)
Lemma sx32_small : forall e, -2^31 <= e < 2^31 -> sx32 (Z_to_bv 64 e) = Z_to_bv 64 e.
Proof.
  intros e He. unfold sx32. f_equal. rewrite Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. change (2 ^ Z.of_N 32) with 4294967296.
  change (Z.div 4294967296 2) with 2147483648. Z.div_mod_to_equations. nia.
Qed.

Lemma shl1_range : forall w, 0 <= w <= 30 -> -2^31 <= Z.shiftl 1 w < 2^31.
Proof.
  intros w H. rewrite Z.shiftl_1_l. split; [pose proof (Z.pow_nonneg 2 w ltac:(lia)); lia|].
  apply Z.pow_lt_mono_r; lia.
Qed.

Lemma init2_seg2 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7 : word) (j : list byte) (lo pv S lv wr ml wb9 st0 W : Z) (body : list byte),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -80) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -80) (di_frame j fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < S -> S + 2^13 <= 2^64 -> S mod 8 = 0 ->
  (pv + 112 <= S \/ S + 5968 <= pv) -> (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (S + 5968 <= lo \/ bv_unsigned sp <= S) ->
  rw_cells psegs m pv (zs_st S) -> rw_cells psegs m S (di_s1 body pv wr wb9 ml) ->
  1 <= ml <= 9 -> 9 <= wb9 <= 15 ->
  (forall m1 : mem,
     mem_inv psegs m1 -> stk psegs m1 lo (bv_unsigned sp + -80) ->
     rw_cells psegs m1 (bv_unsigned sp + -80) (di_frame j fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
     rw_cells psegs m1 pv (zs_st S) -> rw_cells psegs m1 S (di_s2 body pv wr wb9 ml W) ->
     munch [(S, S + 5968)] m m1 -> wmono psegs m m1 ->
     evt psegs Q
       (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 0)
                (Z_to_bv 64 (Z.shiftl 1 wb9)) (Z_to_bv 64 2) (Z_to_bv 64 0) (Z_to_bv 64 AddrU.f_fa_zalloc_hook) a5 a6 a7
                (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 wr) (Z_to_bv 64 ml) (Z_to_bv 64 wb9)
                s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrU.f_deflateInit2_ + 0x224))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 W)
           a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 wr) (Z_to_bv 64 ml) (Z_to_bv 64 wb9)
           s8 s9 s10 s11 t3 t4 t5 t6)
       F (Z_to_bv 64 (addr! (AddrU.f_deflateInit2_ + 0x20c))) fc None m (seg_rom psegs)).
Proof.
  intros until body. intros MI ST LOSP FR PV0 PVH PV8 S0 SH S8 PS PVS SS ZS DS MLR WBR K.
  unfold zs_st in ZS, K. unfold di_s1, di_x in DS. unfold di_frame in FR, K. pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(S, S + 5968)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  r30_cut DS.   (*      the walk below stores into the state *)
  (* ld a4 = zalloc ; ld a3 = opaque ; lw a1 = w_size ; sd a0,96(s1) ; li a2,2 ; mv a0,a3 *)
  do 2 zstep. do 2 zstep. do 2 zstep.
  r30_join DS.
  rewrite (sx32_small (Z.shiftl 1 wb9)) by (apply shl1_range; lia).
  apply K; assumption.
Qed.

Lemma init2_seg3 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7 : word) (j : list byte) (lo pv S lv wr ml wb9 st0 W P : Z) (body : list byte),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -80) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -80) (di_frame j fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < S -> S + 2^13 <= 2^64 -> S mod 8 = 0 ->
  (pv + 112 <= S \/ S + 5968 <= pv) -> (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (S + 5968 <= lo \/ bv_unsigned sp <= S) ->
  rw_cells psegs m pv (zs_st S) -> rw_cells psegs m S (di_s2 body pv wr wb9 ml W) ->
  1 <= ml <= 9 -> 9 <= wb9 <= 15 ->
  (forall m1 : mem,
     mem_inv psegs m1 -> stk psegs m1 lo (bv_unsigned sp + -80) ->
     rw_cells psegs m1 (bv_unsigned sp + -80) (di_frame j fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
     rw_cells psegs m1 pv (zs_st S) -> rw_cells psegs m1 S (di_s3 body pv wr wb9 ml W P) ->
     munch [(S, S + 5968)] m m1 -> wmono psegs m m1 ->
     evt psegs Q
       (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 0)
                (Z_to_bv 64 (Z.shiftl 1 (ml + 7))) (Z_to_bv 64 2) (Z_to_bv 64 0) (Z_to_bv 64 AddrU.f_fa_zalloc_hook) a5 a6 a7
                (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 wr) (Z_to_bv 64 ml) (Z_to_bv 64 wb9)
                s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrU.f_deflateInit2_ + 0x240))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 P)
           a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 wr) (Z_to_bv 64 ml) (Z_to_bv 64 wb9)
           s8 s9 s10 s11 t3 t4 t5 t6)
       F (Z_to_bv 64 (addr! (AddrU.f_deflateInit2_ + 0x228))) fc None m (seg_rom psegs)).
Proof.
  intros until body. intros MI ST LOSP FR PV0 PVH PV8 S0 SH S8 PS PVS SS ZS DS MLR WBR K.
  unfold zs_st in ZS, K. unfold di_s2, di_x in DS. unfold di_frame in FR, K. pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(S, S + 5968)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  r30_cut DS.   (*      the walk below stores into the state *)
  (* ld a4 = zalloc ; ld a3 = opaque ; lw a1 = hash_size ; sd a0,112(s1) ; li a2,2 ; mv a0,a3 *)
  do 2 zstep. do 2 zstep. do 2 zstep.
  r30_join DS.
  rewrite (sx32_small (Z.shiftl 1 (ml + 7))) by (apply shl1_range; lia).
  apply K; assumption.
Qed.
