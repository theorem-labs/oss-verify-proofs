(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSkW4.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Gz_zeroWalkSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zr Require GzZrW4U.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge SysStep Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).

Local Ltac zsimp :=
  repeat match goal with
  | |- context [Z.land ?y 18446744073709551615] => rewrite (GzZrW4U.land64_small y) by lia
  | |- context [Z.land ?y 4294967295] => rewrite (GzZrW4U.land32_small y) by lia
  | |- context [Z.lxor ?y 9223372036854775808] => rewrite (Gz_zeroWalkSU.lxor_add63_z y) by lia
  | |- context [?y mod 18446744073709551616] => rewrite (Z.mod_small y 18446744073709551616) by lia
  | |- context [?y mod 4294967296] => rewrite (Z.mod_small y 4294967296) by lia
  | |- context [?x <? ?y] =>
      first [replace (x <? y) with false by (symmetry; apply Z.ltb_ge; lia)
            | replace (x <? y) with true by (symmetry; apply Z.ltb_lt; lia)]
  | H : context [Z.land ?y 18446744073709551615] |- _ => rewrite (GzZrW4U.land64_small y) in H by lia
  | H : context [Z.land ?y 4294967295] |- _ => rewrite (GzZrW4U.land32_small y) in H by lia
  | H : context [?y mod 18446744073709551616] |- _ => rewrite (Z.mod_small y 18446744073709551616) in H by lia
  end;
  cbn [Z.b2z].
Local Ltac brk_close K :=
  exfalso; try unfold z64 in K; unfold bv_eqb in K;
  rewrite ?negb_true_iff, ?negb_false_iff in K; rewrite ?unsigned_lit_wrap in K;
  first [apply Z.eqb_eq in K | apply Z.eqb_neq in K]; lia.
Local Ltac brx :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      let K := fresh "K" in
      destruct c eqn:K; [ first [brk_close K | clear K] | first [brk_close K | clear K] ];
      [ idtac ]
  end.

Local Ltac zred :=
  cbn [gz_set_next_in gz_set_avail_in gz_have gz_next gz_pos gz_mode gz_fd gz_size gz_want gz_direct gz_junk gz_how
       gz_again gz_start gz_eof gz_past gz_level gz_strategy gz_reset gz_finish gz_skip gz_err gz_avail_in gz_avail_out
       gz_next_in gz_next_out gz_strm gz_msg gz_in gz_out gz_self gz_path gz_path_blk gz_ptr_val].

Local Ltac zcells2 Hc v :=
  unfold gz_cells, c4, c8, pick, gz_next_live, gz_rd, gz_has_def in *; zred;
  rewrite (proj2 (Z.eqb_neq v 0) ltac:(lia)); rewrite Z.add_0_r; exact Hc.

Local Ltac zcells1 Hc :=
  unfold gz_cells, c4, c8;
  rewrite GzZrW4U.zupd_next_live, GzZrW4U.zupd_rd, GzZrW4U.zupd_has_def; unfold GzZrW4U.zupd;
  cbn [gz_set_skip gz_set_pos gz_have gz_next gz_pos gz_mode gz_fd gz_size gz_want gz_direct gz_junk gz_how
       gz_again gz_start gz_eof gz_past gz_level gz_strategy gz_reset gz_finish gz_skip gz_err gz_avail_in gz_avail_out
       gz_next_in gz_next_out];
  lazymatch goal with
  | |- context [Z_to_bv 64 (SysState.s64 ?e)] =>
      rewrite (GzSkW4.Z_to_bv_cong (SysState.s64 e) e) by apply GzSkW4.s64_mod64
  end;
  exact Hc.

 
Lemma zero_loop_body : forall (ra gp tp t0 t1 t2 s1 s3 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (spe : word) (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 -> 0 < gz_size g < 2^31 -> 0 < gz_skip g < 2^63 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  mem_inv psegsUS m ->
  (let n := if gz_skip g <? gz_size g then gz_skip g else gz_size g in
   forall (m' : mem),
     munch [(p + 136, p + 148)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' p (gz_cells (gz_set_next_in (GpBuf 0) (gz_set_avail_in n g)) pa ma ia oa nx st0 jk hw ef rs fn
                             ni no ao pad1 pad2 zr1 zr2) ->
     P (MS (mkR (Z_to_bv 64 (AddrUS.f_gz_zero + 264)) (Z_to_bv 64 (bv_unsigned spe + -48)) gp tp t0 t1 t2 (Z_to_bv 64 p)
                s1 (Z_to_bv 64 p) (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7 (Z_to_bv 64 n) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrUS.f_gz_comp) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR ra (Z_to_bv 64 (bv_unsigned spe + -48)) gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0 a1 a2 a3 a4 a5 a6 a7
                        (Z_to_bv 64 (gz_skip g)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrUS.f_gz_zero + 228)) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Hp HPH Hsz Hsk Hc L1 L2 L3 L4 MI HP.
  pose proof (munch_refl [(p + 136, p + 148)] m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  unfold gz_cells, c4, c8 in Hc.
  cbv zeta in HP.
  zstep. rewrite (Gz_zeroWalkSU.zx32_small_z (gz_size g)) by (clear - Hsz; lia).
  zstep. rewrite (Gz_zeroWalkSU.bv_lts_small (gz_skip g) (gz_size g)) by (clear - Hsz Hsk; lia).
  destruct (Z.ltb_spec (gz_skip g) (gz_size g)) as [K|K].
  - cbv iota. do 6 zstep. zsimp.
    apply evt_done. eapply HP; [exact MU | exact WM | exact MI |]. zcells2 Hc (gz_skip g).
  - cbv iota. do 7 zstep. zsimp.
    apply evt_done. eapply HP; [exact MU | exact WM | exact MI |]. zcells2 Hc (gz_size g).
Qed.

 
Lemma zero_after_comp2 : forall (ra gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p n r : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (spe : word) (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 -> 0 < n < 2^31 -> 0 <= gz_avail_in g <= n -> -2^63 <= gz_skip g < 2^63 ->
  -2^63 <= r < 2^63 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  mem_inv psegsUS m ->
  0 <= gz_pos g -> gz_pos g + (n - gz_avail_in g) < 2^63 -> n - gz_avail_in g <= gz_skip g ->
  (r = -1 -> forall (m' : mem) (a1' a2' a3' a4' s2' : word),
     munch [(p + 16, p + 120)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' p (gz_cells (GzZrW4U.zupd n g) pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     P (MS (mkR ra (Z_to_bv 64 (bv_unsigned spe + -48)) gp tp t0 t1 t2 (Z_to_bv 64 p) s1 (Z_to_bv 64 r)
                a1' a2' a3' a4' a5 a6 a7 s2' (Z_to_bv 64 (-1)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrUS.f_gz_zero + 344)) fc None m' (seg_rom psegsUS))) ->
  (r <> -1 -> gz_skip (GzZrW4U.zupd n g) = 0 -> forall (m' : mem) (a1' a2' a3' a4' s2' : word),
     munch [(p + 16, p + 120)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' p (gz_cells (GzZrW4U.zupd n g) pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     P (MS (mkR ra (Z_to_bv 64 (bv_unsigned spe + -48)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 0) (Z_to_bv 64 r)
                a1' a2' a3' a4' a5 a6 a7 s2' (Z_to_bv 64 (-1)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrUS.f_gz_zero + 356)) fc None m' (seg_rom psegsUS))) ->
  (r <> -1 -> gz_skip (GzZrW4U.zupd n g) <> 0 -> forall (m' : mem) (a1' a2' a3' a4' : word),
     munch [(p + 16, p + 120)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' p (gz_cells (GzZrW4U.zupd n g) pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     P (MS (mkR ra (Z_to_bv 64 (bv_unsigned spe + -48)) gp tp t0 t1 t2 (Z_to_bv 64 p) s1 (Z_to_bv 64 r)
                a1' a2' a3' a4' a5 a6 a7 (Z_to_bv 64 (gz_skip (GzZrW4U.zupd n g))) (Z_to_bv 64 (-1))
                s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrUS.f_gz_zero + 228)) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR ra (Z_to_bv 64 (bv_unsigned spe + -48)) gp tp t0 t1 t2 (Z_to_bv 64 p) s1
                        (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 n) (Z_to_bv 64 (-1)) s4 s5 s6 s7 s8 s9 s10 s11
                        t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrUS.f_gz_zero + 264)) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Hp HPH Hn Hav Hsk Hr Hc L1 L2 L3 L4 MI Hpos Hpc Hck HF HD HL.
  pose proof (munch_refl [(p + 16, p + 120)] m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  pose proof (GzZrW4U.zupd_skip n g) as ZS.
  unfold gz_cells, c4, c8 in Hc.
  set (av := gz_avail_in g) in *. set (pos := gz_pos g) in *. set (skip := gz_skip g) in *.
  zstep. rewrite (sx32_small av) by (clear - Hav Hn; lia).
  do 4 zstep.
  rewrite (swrap32_id (n - av)) by (clear - Hav Hn; lia).
  zsimp.
  do 3 zstep. zsimp.
  zstep. first [br_f G; try clear G | if_false].
  do 5 zstep.
  assert (CASES : n - av = 0 \/ n - av <> 0) by lia.
  destruct CASES as [E0|E0];
    zsimp; zstep; first [br_f G; try clear G | if_false]; zstep; zsimp.
  all: destruct (Z.eq_dec r (-1)) as [E|E].
  1, 3: subst r; zstep; brx;
        apply evt_done; eapply HF; [reflexivity | exact MU | exact WM | exact MI |]; zcells1 Hc.
  all: zstep; brx.
  all: destruct (Z.eq_dec (skip - (n - av)) 0) as [E2|E2].
  1, 3: zstep; brx; zstep; zstep;
        apply evt_done; eapply HD; [exact E | rewrite ZS; exact E2 | exact MU | exact WM | exact MI |]; zcells1 Hc.
  all: zstep; brx;
       apply evt_done; eapply HL; [exact E | rewrite ZS; exact E2 | exact MU | exact WM | exact MI |]; zcells1 Hc.
Qed.
