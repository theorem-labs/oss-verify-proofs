(*              (          , C' gate:              /                 ): ZdInitRawU's layer A walks, part 5 of 5 (cut at a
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdInitRawU0 ZdInitRawU1 ZdInitRawU2 ZdInitRawU3.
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
(** ** Segment 5: the pending_buf zalloc returned (B). pending_buf / pending_buf_size stored; any NULL among window,
    prev, head, pending_buf -> the failure tail (status = FINISH_STATE, strm->msg = ERR_MSG(Z_MEM_ERROR), deflateEnd);
    else the overflow trap on pending_buf + lit_bufsize, sym_buf, level, strategy, sym_end, method, the frame
    released, and the tail jump to deflateReset(strm) *)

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
  [CB 48 (firstn 48 (repeat (Z_to_bv 8 0) 64)); C8 (Z_to_bv 64 AddrU.d_lit_zerr_insufficient_memory); C8 (Z_to_bv 64 S);
   C8 (Z_to_bv 64 AddrU.f_fa_zalloc_hook); C8 (Z_to_bv 64 AddrU.f_fa_zfree_hook); C8 (Z_to_bv 64 0);
   CB 24 (repeat (Z_to_bv 8 0) 24)].

(** the failure tail (+ 0x2e4) on to `jal deflateEnd` (+ 0x308) *)
Lemma init2_fail : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7 : word) (j : list byte) (lo pv S lv wr ml wb9 st0 W P H B : Z) (body : list byte),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -80) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -80) (di_frame j fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < S -> S + 2^13 <= 2^64 -> S mod 8 = 0 ->
  (pv + 112 <= S \/ S + 5968 <= pv) -> (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (S + 5968 <= lo \/ bv_unsigned sp <= S) ->
  (pv + 112 <= AddrU.img_lo \/ AddrU.img_hi <= pv) -> (S + 5968 <= AddrU.img_lo \/ AddrU.img_hi <= S) ->
  ro_cells psegs m AddrU.a_deflateInit2__1 [C8 (Z_to_bv 64 AddrU.d_z_errmsg)] ->
  ro_cells psegs m (addr! (AddrU.d_z_errmsg + 48)) [C8 (Z_to_bv 64 AddrU.d_lit_zerr_insufficient_memory)] ->
  rw_cells psegs m pv (zs_st S) -> rw_cells psegs m S (di_s5 body pv 42 wr wb9 ml W P H B) ->
  (forall m1 : mem,
     mem_inv psegs m1 -> stk psegs m1 lo (bv_unsigned sp + -80) ->
     rw_cells psegs m1 (bv_unsigned sp + -80) (di_frame j fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
     rw_cells psegs m1 pv (zs_fail S) -> rw_cells psegs m1 S (di_s5 body pv 666 wr wb9 ml W P H B) ->
     munch [(S, S + 5968); (pv + 48, pv + 56)] m m1 -> wmono psegs m m1 ->
     evt psegs Q
       (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_deflateInit2_ + 0x31c))) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2
                (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 pv) (Z_to_bv 64 AddrU.d_lit_zerr_insufficient_memory)
                (Z_to_bv 64 (-48)) a3 a4 a5 a6 a7
                (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 wr) (Z_to_bv 64 ml) (Z_to_bv 64 wb9)
                s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrU.f_deflateEnd) fc None m1 (seg_rom psegs))) ->
  evt psegs Q (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 pv) (Z_to_bv 64 S) a0
           a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 wr) (Z_to_bv 64 ml) (Z_to_bv 64 wb9)
           s8 s9 s10 s11 t3 t4 t5 t6)
       F (Z_to_bv 64 (addr! (AddrU.f_deflateInit2_ + 0x2f4))) fc None m (seg_rom psegs)).
Proof.
  intros until body. intros MI ST LOSP FR PV0 PVH PV8 S0 SH S8 PS PVS SS PVI SI GOT ZE ZS DS K.
  unfold zs_st in ZS. unfold zs_fail in K. unfold di_s5, di_x in DS, K. unfold di_frame in FR, K.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(S, S + 5968); (pv + 48, pv + 56)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  r30_cut DS.   (*      the walk below stores into the state *)
  (* auipc + ld = &z_errmsg ; li a1,666 ; li a2,-48 ; sw a1,8(s1) ; beq a0,a2 (the pointer-overflow trap) *)
  do 2 zstep. do 2 zstep. do 2 zstep. blit.
  (* ld a1,48(a0) = z_errmsg[6] ; sd a1,48(s0) ; mv a0,s0 ; jal deflateEnd *)
  do 2 zstep. do 2 zstep.
  r30_join DS.
  apply K; assumption.
Qed.

Lemma init2_seg5 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7 : word) (j : list byte) (lo pv S lv wr ml wb9 st0 W P H B : Z) (body : list byte),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -80) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -80) (di_frame j fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < S -> S + 2^13 <= 2^64 -> S mod 8 = 0 ->
  (pv + 112 <= S \/ S + 5968 <= pv) -> (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (S + 5968 <= lo \/ bv_unsigned sp <= S) ->
  rw_cells psegs m pv (zs_st S) -> rw_cells psegs m S (di_s4 body pv wr wb9 ml W P H) ->
  1 <= ml <= 9 -> 9 <= wb9 <= 15 -> 0 <= W < 2^64 -> 0 <= P < 2^64 -> 0 <= H < 2^64 -> 0 <= B -> B + 2^20 <= 2^64 ->
  (pv + 112 <= AddrU.img_lo \/ AddrU.img_hi <= pv) -> (S + 5968 <= AddrU.img_lo \/ AddrU.img_hi <= S) ->
  ro_cells psegs m AddrU.a_deflateInit2__1 [C8 (Z_to_bv 64 AddrU.d_z_errmsg)] ->
  ro_cells psegs m (addr! (AddrU.d_z_errmsg + 48)) [C8 (Z_to_bv 64 AddrU.d_lit_zerr_insufficient_memory)] ->
  (* a NULL among the four: the failure tail at deflateEnd's entry *)
  (forall m1 : mem,
     mem_inv psegs m1 -> stk psegs m1 lo (bv_unsigned sp + -80) ->
     rw_cells psegs m1 (bv_unsigned sp + -80) (di_frame j fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
     rw_cells psegs m1 pv (zs_fail S) -> rw_cells psegs m1 S (di_s5 body pv 666 wr wb9 ml W P H B) ->
     munch [(S, S + 5968); (pv + 48, pv + 56)] m m1 -> wmono psegs m m1 ->
     (W = 0 \/ P = 0 \/ H = 0 \/ B = 0) ->
     forall a3' : word,
     evt psegs Q
       (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_deflateInit2_ + 0x31c))) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2
                (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 pv) (Z_to_bv 64 AddrU.d_lit_zerr_insufficient_memory)
                (Z_to_bv 64 (-48)) a3' a4 a5 a6 a7
                (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 wr) (Z_to_bv 64 ml) (Z_to_bv 64 wb9)
                s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrU.f_deflateEnd) fc None m1 (seg_rom psegs))) ->
  (* all four granted: the frame released, at deflateReset's entry with a0 = strm *)
  (forall (m1 : mem) (a1' a2' a3' : word),
     mem_inv psegs m1 -> stk psegs m1 lo (bv_unsigned sp) ->
     rw_cells psegs m1 pv (zs_st S) -> rw_cells psegs m1 S (di_ok body pv wr wb9 ml lv st0 W P H B) ->
     munch [(S, S + 5968); (pv + 48, pv + 56)] m m1 -> wmono psegs m m1 ->
     W <> 0 -> P <> 0 -> H <> 0 -> B <> 0 ->
     evt psegs Q
       (MS (mkR fra sp gp tp t0 t1 t2 fs0 fs1 (Z_to_bv 64 pv) a1' a2' a3' a4 a5 a6 a7 fs2 fs3 fs4 fs5 fs6 fs7
                s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrU.f_deflateReset) fc None m1 (seg_rom psegs))) ->
  evt psegs Q (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 B)
           a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 wr) (Z_to_bv 64 ml) (Z_to_bv 64 wb9)
           s8 s9 s10 s11 t3 t4 t5 t6)
       F (Z_to_bv 64 (addr! (AddrU.f_deflateInit2_ + 0x268))) fc None m (seg_rom psegs)).
Proof.
  intros until body. intros MI ST LOSP FR PV0 PVH PV8 S0 SH S8 PS PVS SS ZS DS MLR WBR WR PR HR B0 BH PVI SI GOT ZE KF KO.
  unfold zs_st in ZS. unfold di_s4, di_x in DS. pose proof FR as FR0. unfold di_frame in FR. pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(S, S + 5968); (pv + 48, pv + 56)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  r30_cut DS.   (*      the six steps below store into the state *)
  (* lwu a1 = lit_bufsize ; ld a2 = window ; slli a3 ; sd a0,16(s1) ; sd a3,24(s1) ; beqz a2 *)
  do 2 zstep. do 2 zstep. do 2 zstep.
  r30_join DS.
  rewrite (pbs_val ml), (zx32_lbs ml) in * by lia.
  pose proof (lbs_range ml MLR) as LBR.
  (* the failure tail from any of the four tests, with the memory at the test *)
  assert (FAIL : forall (m0 : mem) (a0 a1 a2 a3 : word), W = 0 \/ P = 0 \/ H = 0 \/ B = 0 ->
            mem_inv psegs m0 -> stk psegs m0 lo (bv_unsigned sp + -80) ->
            rw_cells psegs m0 (bv_unsigned sp + -80) (di_frame j fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
            rw_cells psegs m0 pv (zs_st S) -> rw_cells psegs m0 S (di_s5 body pv 42 wr wb9 ml W P H B) ->
            ro_cells psegs m0 AddrU.a_deflateInit2__1 [C8 (Z_to_bv 64 AddrU.d_z_errmsg)] ->
            ro_cells psegs m0 (addr! (AddrU.d_z_errmsg + 48)) [C8 (Z_to_bv 64 AddrU.d_lit_zerr_insufficient_memory)] ->
            munch [(S, S + 5968); (pv + 48, pv + 56)] m m0 -> wmono psegs m m0 ->
            evt psegs Q (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 pv) (Z_to_bv 64 S) a0
                     a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 wr)
                     (Z_to_bv 64 ml) (Z_to_bv 64 wb9) s8 s9 s10 s11 t3 t4 t5 t6)
                 F (Z_to_bv 64 (addr! (AddrU.f_deflateInit2_ + 0x2f4))) fc None m0 (seg_rom psegs))).
  { intros mq a0 a1q a2q a3q NUL MIq STq FRq ZSq DSq GOTq ZEq MUq WMq.
    eapply (init2_fail Q mq F fc ra sp gp tp t0 t1 t2 a0 a1q a2q a3q a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6
              fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7 j lo pv S lv wr ml wb9 st0 W P H B body); try assumption.
    intros mr MIr STr FRr ZSr DSr MUr WMr.
    exact (KF mr MIr STr FRr ZSr DSr (munch_trans _ _ _ _ MUq MUr) (wmono_trans _ _ _ _ WMq WMr) NUL a3q). }
  destruct (Z.eq_dec W 0) as [W0|W0].
  { bto BW. apply FAIL; [left; exact W0| assumption ..]. }
  bfo BW.
  (* ld a2 = prev ; beqz *)
  zstep. zstep.
  destruct (Z.eq_dec P 0) as [P0|P0].
  { bto BP. apply FAIL; [right; left; exact P0| assumption ..]. }
  bfo BP.
  (* ld a2 = head ; beqz *)
  zstep. zstep.
  destruct (Z.eq_dec H 0) as [H0|H0].
  { bto BH'. apply FAIL; [right; right; left; exact H0| assumption ..]. }
  bfo BH'.
  (* beqz a0 (pending_buf) *)
  zstep.
  destruct (Z.eq_dec B 0) as [B00|B00].
  { bto BB. apply FAIL; [right; right; right; exact B00| assumption ..]. }
  bfo BB.
  (* not a2,a0 ; bltu a2,a1 (the overflow trap on pending_buf + lit_bufsize) *)
  zstep. zstep. rewrite (lxor_ones64 B) by lia. br_f BT. try clear BT.
  (* sym_buf, level, strategy, sym_end, method ; mv a0,s0 ; the NINE loads (1.4: s7 too) ; addi sp ; j deflateReset *)
  r30_cut DS.   (*      the 22 steps below store into the state *)
  do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep.
  do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep.
  r30_join DS.
  rewrite symend_val in *.
  release_frame FR ST (bv_unsigned sp).
  eapply KO; try eassumption.
Qed.

(** after deflateEnd returned (+ 0x30c): Z_MEM_ERROR through the epilogue *)
Lemma init2_seg6 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7 : word) (j : list byte) (lo : Z),
  stk psegs m lo (bv_unsigned sp + -80) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -80) (di_frame j fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
  evt psegs (fun ms' => ms' = MS (mkR fra sp gp tp t0 t1 t2 fs0 fs1 (Z_to_bv 64 (-4)) a1 a2 a3 a4 a5 a6 a7
                                        fs2 fs3 fs4 fs5 fs6 fs7 s8 s9 s10 s11 t3 t4 t5 t6)
                               F (ret_pc fra) fc None m (seg_rom psegs) /\ stk psegs m lo (bv_unsigned sp))
    (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateInit2_ + 0x31c))) fc None m (seg_rom psegs)).
Proof.
  intros until lo. intros ST LOSP FR.
  (* li a0,-4 *)
  zstep.
  exact (init2_ret m F fc fra sp gp tp t0 t1 t2 fs0 fs1 _ a1 a2 a3 a4 a5 a6 a7 fs2 fs3 fs4 fs5 fs6 fs7 s8 s9 s10 s11 t3 t4 t5 t6
           ra s0 s1 s2 s3 s4 s5 s6 s7 j lo ST LOSP FR).
Qed.
