(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem CellBridge InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require A_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import A_drkStmtS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import A_dkitF. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import A_drStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdParamsA1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdParamsA2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdLiftKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Abbreviation mem := (word -> option byte).
Definition slidA (ws v : Z) : Z := if ws <=? v then v - ws else 0.
Lemma slidA_range : forall ws v, 1 <= ws -> 0 <= v < 2^16 -> 0 <= slidA ws v < 2^16.
Proof. intros ws v Hw Hv. unfold slidA. destruct (Z.leb_spec ws v); lia. Qed.
Lemma slide_wordA : forall v ws, 0 <= v < 2^16 -> 1 <= ws <= 2^15 ->
  Z.land (Z.land (Z.b2z (v <? ws) + -1) 18446744073709551615) (Z.land (v + - ws) 18446744073709551615) = slidA ws v.
Proof.
  intros v ws Hv Hw. unfold slidA.
  destruct (Z.ltb_spec v ws), (Z.leb_spec ws v); try lia; cbn [Z.b2z].
  - change (Z.land (1 + -1) 18446744073709551615) with 0. apply Z.land_0_l.
  - assert (E : Z.land (v + - ws) 18446744073709551615 = v - ws).
    { change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. lia. }
    rewrite E. change (Z.land (0 + -1) 18446744073709551615) with (Z.ones 64).
    rewrite Z.land_comm, Z.land_ones by lia. apply Z.mod_small. lia.
Qed.
Lemma zx32_smallA : forall e, 0 <= e < 2^32 -> zx32 (Z_to_bv 64 e) = Z_to_bv 64 e.
Proof. intros e He. unfold zx32. rewrite (unsigned_lit e) by lia. rewrite Z.mod_small by lia. reflexivity. Qed.
Lemma swrap_decA : forall n, 1 <= n <= 2^30 -> bv_swrap 32 (n + -1) = n - 1.
Proof.
  intros n Hn. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.
Lemma rw_C2_cellA : forall (m : mem) a v, rw_cells psegsAUS m a [C2 (Z_to_bv 64 v)] -> MemRel.cell psegsAUS m a 2 v.
Proof.
  intros m a v H. apply CellBridge.cell_ov.
  pose proof (rw_cells_read psegsAUS m a [C2 (Z_to_bv 64 v)] 0 (C2 (Z_to_bv 64 v)) H eq_refl) as R.
  rewrite Z.add_0_r in R. cbn [cbytes] in R. rewrite CellBridge.le2_Z_to_bv in R. exact R.
Qed.
Lemma wr_at_subP : forall (m : mem) A n A' n', Mem.wr_at psegsAUS m A n -> A <= A' -> A' + n' <= A + n ->
  Mem.wr_at psegsAUS m A' n'.
Proof.
  intros m A n A' n' (H0 & H1 & H) LA LB. split; [lia|]. split; [lia|].
  intros i Hi. replace (A' + i) with (A + (A' - A + i)) by lia. apply H. lia.
Qed.
Lemma cell_rw_C2_inA : forall (m : mem) a v A n, MemRel.cell psegsAUS m a 2 v -> wr_at psegsAUS m A n ->
  A <= a -> a + 2 <= A + n -> 0 <= a -> rw_cells psegsAUS m a [C2 (Z_to_bv 64 v)].
Proof.
  intros m a v A n C W H1 H2 H3. pose proof W as (WB0 & WB1 & _).
  split; [apply (CellBridge.cell_ro_cells_C2 psegsAUS m a v C); lia|].
  cbn [cells_size csize]. apply (wr_at_subP m A n); first [exact W | lia].
Qed.
Lemma slide_cells_stepA : forall (m m' : mem) P hs n ws (f : Z -> Z),
  MemRel.cells psegsAUS m P 2 2 hs (fun i => if i <? n then f i else slidA ws (f i)) ->
  munch [(P + 2 * (n - 1), P + 2 * (n - 1) + 2)] m m' -> 1 <= n <= hs -> 0 <= P -> P + 2 * hs <= 2^64 ->
  MemRel.cell psegsAUS m' (P + 2 * (n - 1)) 2 (slidA ws (f (n - 1))) ->
  MemRel.cells psegsAUS m' P 2 2 hs (fun i => if i <? n - 1 then f i else slidA ws (f i)).
Proof.
  intros m m' P hs n ws f C MU Hn HP HPH C1 i Hi.
  destruct (Z.eq_dec i (n - 1)) as [->|Ni].
  - rewrite (proj2 (Z.ltb_ge (n - 1) (n - 1)) ltac:(lia)). exact C1.
  - replace (if i <? n - 1 then f i else slidA ws (f i)) with (if i <? n then f i else slidA ws (f i))
      by (destruct (Z.ltb_spec i n), (Z.ltb_spec i (n - 1)); first [reflexivity | lia]).
    eapply ZdLiftKitA.cell_munchA; [apply (C i Hi) | exact MU | cbn [disjoint_from]; split; [lia | exact I] | lia
                                    | cbn; lia].
Qed.
Lemma slide_cells_allA : forall (m : mem) P hs ws (f : Z -> Z),
  MemRel.cells psegsAUS m P 2 2 hs (fun i => if i <? 0 then f i else slidA ws (f i)) ->
  MemRel.cells psegsAUS m P 2 2 hs (fun i => slidA ws (f i)).
Proof.
  intros m P hs ws f C i Hi. specialize (C i Hi). cbv beta in C. rewrite (proj2 (Z.ltb_ge i 0) ltac:(lia)) in C. exact C.
Qed.
Lemma slide_cells_noneA : forall (m : mem) P hs ws (f : Z -> Z),
  MemRel.cells psegsAUS m P 2 2 hs f -> MemRel.cells psegsAUS m P 2 2 hs (fun i => if i <? hs then f i else slidA ws (f i)).
Proof.
  intros m P hs ws f C i Hi. cbv beta. rewrite (proj2 (Z.ltb_lt i hs) ltac:(lia)). exact (C i Hi).
Qed.
Lemma cells2_munchA : forall W (m m' : mem) P n (f : Z -> Z), MemRel.cells psegsAUS m P 2 2 n f -> munch W m m' ->
  0 <= P -> P + 2 * n <= 2^64 -> (forall i, 0 <= i < n -> disjoint_from W (P + 2 * i) 2) ->
  MemRel.cells psegsAUS m' P 2 2 n f.
Proof.
  intros W m m' P n f C MU HP HPn D i Hi.
  eapply ZdLiftKitA.cell_munchA; [apply C; exact Hi | exact MU | exact (D i Hi) | lia | cbn; lia].
Qed.
Local Ltac sx0 := replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
Section Walk.
Context {rc : runConstT}.
Lemma ash_loop1 : forall (K : nat) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (Q : machine_state -> Prop) (m0 m : mem) (F : bvmap 5 word)
    (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (s ws hs ph n SVH : Z) (NH : nat) (fh : Z -> Z),
  Z.to_nat n = K -> 1 <= n <= hs -> 256 <= hs <= 65536 -> 1 <= ws <= 32768 -> 0 < ph -> ph mod 8 = 0 ->
  ph + 2 * hs <= 2^47 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG ph (2 * hs) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG SVH (Z.of_nat NH) ->
  id (SVH = Z.shiftr ph 3 + 2147450880) -> Z.of_nat NH = (2 * hs + 7) / 8 ->
  (ph + 2 * hs <= SVH \/ SVH + Z.of_nat NH <= ph) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Arr.u8ro OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m0 SVH (repeat (Z_to_bv 8 0) NH) ->
  (forall i, 0 <= i < hs -> 0 <= fh i < 2^16) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(ph, ph + 2 * hs)] m0 m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m0 m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wr_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m0 ph (2 * hs) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m ph 2 2 hs (fun i => if i <? n then fh i else OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdParamsA7.slidA ws (fh i)) ->
  (forall (m1 : mem) (t0' t1' a1' a4' a5' a6' a7' : word),
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(ph, ph + 2 * hs)] m0 m1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m0 m1 ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m1 ph 2 2 hs (fun i => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdParamsA7.slidA ws (fh i)) ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 x2 x3 x4 t0' t1' x7 x8 x9 (Z_to_bv 64 s) a1' (Z_to_bv 64 2147450880) (Z_to_bv 64 ws) a4' a5' a6' a7'
                x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_slide_hash + 0xe8)) fc None m1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 s) (Z_to_bv 64 (ph + 2 * (n - 1))) (Z_to_bv 64 2147450880)
             (Z_to_bv 64 ws) (Z_to_bv 64 n) (Z_to_bv 64 (ph + 2 * n)) (Z_to_bv 64 0) (Z_to_bv 64 3)
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_slide_hash + 0x90)) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
Proof.
  induction K as [K IH] using lt_wf_ind.
  intros RNG Q m0 m F fc x1 x2 x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    s ws hs ph n SVH NH fh HK HN HSR WSR PH0 PH8 PHH RH RHS ESVH HNH DJ SZH FR MI MU WM WR C KX.
  zstep. brF_f KTa. clear KTa. zstep. if_false.
  zstep. zstep.
  replace (Z.shiftr (ph + 2 * (n - 1)) 3 + 2147450880) with (SVH + (2 * (n - 1)) / 8)
    by (symmetry; unfold id in ESVH; apply (shb_offg ph); [lia | lia | exact ESVH | lia]).
  pose proof (u8ro_transport psegsAUS _ m0 m SVH _ SZH MU
                ltac:(cbn [disjoint_from]; rewrite repeat_length; split; [clear - DJ; lia | exact I])) as SZH1.
  assert (KH : (Z.to_nat ((2 * (n - 1)) / 8) < NH)%nat) by (clear - HNH HN HSR; Z.div_mod_to_equations; lia).
  pose proof (u8ro_read psegsAUS m SVH (repeat (Z_to_bv 8 0) NH) ((2 * (n - 1)) / 8) (Z_to_bv 8 0)
                (wa (SVH + (2 * (n - 1)) / 8)) SZH1 (A_u16.zeros_nth NH _ KH)
                ltac:(clear - HN; Z.div_mod_to_equations; lia) eq_refl) as RDH.
  zstep. sx0. zstep. if_false.
  pose proof (FR (n - 1) ltac:(lia)) as FRn.
  assert (CN : rw_cells psegsAUS m (ph + 2 * (n - 1)) [C2 (Z_to_bv 64 (fh (n - 1)))]).
  { eapply cell_rw_C2_inA; [| exact (wr_at_transport psegsAUS m0 m _ _ WR WM) | lia | lia | lia].
    pose proof (C (n - 1) ltac:(lia)) as C1. cbv beta in C1. rewrite (proj2 (Z.ltb_lt (n - 1) n) ltac:(lia)) in C1.
    exact C1. }
  zstep. replace (ph + 2 * n + -2) with (ph + 2 * (n - 1)) by lia.
  remember (ph + 2 * (n - 1)) as pa eqn:Epa in *.
  pose proof (munch_refl [(pa, pa + 2)] m) as MU1.
  zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (zx16_small (fh (n - 1))) in * by lia. rewrite (unsigned_lit (fh (n - 1))) in * by lia.
  rewrite (Z.mod_small (fh (n - 1)) 65536) in * by lia.
  rewrite (slide_wordA (fh (n - 1)) ws) in * by lia. rewrite (swrap_decA n) in * by lia.
  zstep. zstep. zstep.
  match goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) => rename mx into m2 end.
  pose proof (slidA_range ws (fh (n - 1)) ltac:(lia) FRn) as SR1.
  assert (C' : MemRel.cells psegsAUS m2 ph 2 2 hs (fun i => if i <? n - 1 then fh i else slidA ws (fh i))).
  { subst pa. eapply slide_cells_stepA; [exact C | exact MU1 | lia | lia | lia | apply rw_C2_cellA; eassumption]. }
  subst pa.
  destruct (Z.eq_dec n 1) as [E1|N1].
  - replace (n - 1) with 0 in * by lia.
    rewrite ZdParamsA2.eqb_lit_eqA. cbn [negb].
    zstep.
    eapply KX; [eassumption | eassumption | eassumption | apply slide_cells_allA; exact C'].
  - rewrite (ZdParamsA1.eqb_lit_neqA (n - 1) 0) by lia. cbn [negb].
    replace (ph + 2 * (n - 1) + -2) with (ph + 2 * (n - 1 - 1)) by lia.
    eapply (IH (Z.to_nat (n - 1)) ltac:(lia) RNG Q m0 m2 F fc x1 x2 x3 x4 _ _ x7 x8 x9 x18 x19 x20 x21 x22
              x23 x24 x25 x26 x27 x28 x29 x30 x31 s ws hs ph (n - 1) SVH NH fh);
      first [reflexivity | lia | eassumption].
Qed.
Lemma ash_loop2 : forall (K : nat) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (Q : machine_state -> Prop) (m0 m : mem) (F : bvmap 5 word)
    (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (s ws pp n SVP : Z) (NP : nat) (fp : Z -> Z),
  Z.to_nat n = K -> 1 <= n <= ws -> 1 <= ws <= 32768 -> 0 < pp -> pp mod 8 = 0 -> pp + 2 * ws <= 2^47 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG pp (2 * ws) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG SVP (Z.of_nat NP) ->
  id (SVP = Z.shiftr pp 3 + 2147450880) -> Z.of_nat NP = (2 * ws + 7) / 8 ->
  (pp + 2 * ws <= SVP \/ SVP + Z.of_nat NP <= pp) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Arr.u8ro OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m0 SVP (repeat (Z_to_bv 8 0) NP) ->
  (forall i, 0 <= i < ws -> 0 <= fp i < 2^16) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(pp, pp + 2 * ws)] m0 m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m0 m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wr_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m0 pp (2 * ws) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m pp 2 2 ws (fun i => if i <? n then fp i else OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdParamsA7.slidA ws (fp i)) ->
  (forall (m1 : mem) (t0' t1' a1' a4' a5' a6' a7' : word),
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(pp, pp + 2 * ws)] m0 m1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m0 m1 ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m1 pp 2 2 ws (fun i => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdParamsA7.slidA ws (fp i)) ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 x2 x3 x4 t0' t1' x7 x8 x9 (Z_to_bv 64 s) a1' (Z_to_bv 64 2147450880) (Z_to_bv 64 ws) a4' a5' a6' a7'
                x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_slide_hash + 0x188)) fc None m1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 s) (Z_to_bv 64 (pp + 2 * (n - 1)))
             (Z_to_bv 64 2147450880) (Z_to_bv 64 ws) (Z_to_bv 64 (pp + 2 * n)) (Z_to_bv 64 0) (Z_to_bv 64 3) (Z_to_bv 64 n)
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_slide_hash + 0x130)) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
Proof.
  induction K as [K IH] using lt_wf_ind.
  intros RNG Q m0 m F fc x1 x2 x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
    x31 s ws pp n SVP NP fp HK HN WSR PP0 PP8 PPH RP RPS ESVP HNP DJ SZP FR MI MU WM WR C KX.
  zstep. brF_f KTa. clear KTa. zstep. if_false.
  zstep. zstep.
  replace (Z.shiftr (pp + 2 * (n - 1)) 3 + 2147450880) with (SVP + (2 * (n - 1)) / 8)
    by (symmetry; unfold id in ESVP; apply (shb_offg pp); [lia | lia | exact ESVP | lia]).
  pose proof (u8ro_transport psegsAUS _ m0 m SVP _ SZP MU
                ltac:(cbn [disjoint_from]; rewrite repeat_length; split; [clear - DJ; lia | exact I])) as SZP1.
  assert (KH : (Z.to_nat ((2 * (n - 1)) / 8) < NP)%nat) by (clear - HNP HN WSR; Z.div_mod_to_equations; lia).
  pose proof (u8ro_read psegsAUS m SVP (repeat (Z_to_bv 8 0) NP) ((2 * (n - 1)) / 8) (Z_to_bv 8 0)
                (wa (SVP + (2 * (n - 1)) / 8)) SZP1 (A_u16.zeros_nth NP _ KH)
                ltac:(clear - HN; Z.div_mod_to_equations; lia) eq_refl) as RDP.
  zstep. sx0. zstep. if_false.
  pose proof (FR (n - 1) ltac:(lia)) as FRn.
  assert (CN : rw_cells psegsAUS m (pp + 2 * (n - 1)) [C2 (Z_to_bv 64 (fp (n - 1)))]).
  { eapply cell_rw_C2_inA; [| exact (wr_at_transport psegsAUS m0 m _ _ WR WM) | lia | lia | lia].
    pose proof (C (n - 1) ltac:(lia)) as C1. cbv beta in C1. rewrite (proj2 (Z.ltb_lt (n - 1) n) ltac:(lia)) in C1.
    exact C1. }
  zstep. replace (pp + 2 * n + -2) with (pp + 2 * (n - 1)) by lia.
  remember (pp + 2 * (n - 1)) as pa eqn:Epa in *.
  pose proof (munch_refl [(pa, pa + 2)] m) as MU1.
  zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (zx16_small (fp (n - 1))) in * by lia. rewrite (unsigned_lit (fp (n - 1))) in * by lia.
  rewrite (Z.mod_small (fp (n - 1)) 65536) in * by lia.
  rewrite (slide_wordA (fp (n - 1)) ws) in * by lia. rewrite (swrap_decA n) in * by lia.
  zstep. zstep. zstep.
  match goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) => rename mx into m2 end.
  pose proof (slidA_range ws (fp (n - 1)) ltac:(lia) FRn) as SR1.
  assert (C' : MemRel.cells psegsAUS m2 pp 2 2 ws (fun i => if i <? n - 1 then fp i else slidA ws (fp i))).
  { subst pa. eapply slide_cells_stepA; [exact C | exact MU1 | lia | lia | lia | apply rw_C2_cellA; eassumption]. }
  subst pa.
  destruct (Z.eq_dec n 1) as [E1|N1].
  - replace (n - 1) with 0 in * by lia.
    rewrite ZdParamsA2.eqb_lit_eqA. cbn [negb].
    zstep.
    eapply KX; [eassumption | eassumption | eassumption | apply slide_cells_allA; exact C'].
  - rewrite (ZdParamsA1.eqb_lit_neqA (n - 1) 0) by lia. cbn [negb].
    replace (pp + 2 * (n - 1) + -2) with (pp + 2 * (n - 1 - 1)) by lia.
    eapply (IH (Z.to_nat (n - 1)) ltac:(lia) RNG Q m0 m2 F fc x1 x2 x3 x4 _ _ x7 x8 x9 x18 x19 x20 x21 x22
              x23 x24 x25 x26 x27 x28 x29 x30 x31 s ws pp (n - 1) SVP NP fp);
      first [reflexivity | lia | eassumption].
Qed.
End Walk.
Definition slide_postA (F : bvmap 5 word) (fc : bv 32)
    (ra gp tp t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (lo sp s ws hs ph pp : Z)
    (fh fp : Z -> Z) (m : mem) (ms' : machine_state) : Prop :=
  exists (t0' t1' a0' a1' a2' a3' a4' a5' a6' a7' : word) (m' : mem),
    ms' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR ra (Z_to_bv 64 sp) gp tp t0' t1' t2 s0 s1 a0' a1' a2' a3' a4' a5' a6' a7'
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc ra) fc None m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(ph, ph + 2 * hs); (pp, pp + 2 * ws); (sp - 16, sp); (s + 5960, s + 5964)] m m'
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m m' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m'
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' lo sp
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' ph 2 2 hs (fun i => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdParamsA7.slidA ws (fh i))
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' pp 2 2 ws (fun i => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdParamsA7.slidA ws (fp i))
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' (s + 5960) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 1)].
Section Walk.
Context {rc : runConstT}.
Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.
Local Ltac hide H := let T := type of H in change (id T) in H.
Local Ltac unhide H := unfold id in H.
Lemma slide_hashA : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo sp s ws hs ph pp : Z) (fh fp : Z -> Z) (jsl : word),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (sp - 16) 16 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG s 5968 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of s) 746 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG ph (2 * hs) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of ph) (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz ph (2 * hs))) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG pp (2 * ws) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of pp) (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz pp (2 * ws))) ->
  lo + 16 <= sp -> sp mod 16 = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO <= lo -> sp <= 2 ^ 47 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m lo sp -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m -> (s + 5968 <= lo \/ sp <= s) ->
  0 < s -> s mod 8 = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng s 5968 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.ro_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (s + 80) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 ws)] -> 256 <= ws <= 32768 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.ro_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (s + 112) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 pp); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 ph)] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.ro_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (s + 132) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 hs)] -> 256 <= hs <= 65536 ->
  0 < ph -> ph mod 8 = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng ph (2 * hs) -> 0 < pp -> pp mod 8 = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng pp (2 * ws) ->
  (ph + 2 * hs <= pp \/ pp + 2 * ws <= ph) -> (s + 5968 <= ph \/ ph + 2 * hs <= s) ->
  (s + 5968 <= pp \/ pp + 2 * ws <= s) ->
  (ph + 2 * hs <= lo \/ sp <= ph) -> (pp + 2 * ws <= lo \/ sp <= pp) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m s 5968 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m ph (2 * hs) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m pp (2 * ws) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m ph 2 2 hs fh -> (forall i, 0 <= i < hs -> 0 <= fh i < 2^16) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wr_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m ph (2 * hs) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m pp 2 2 ws fp -> (forall i, 0 <= i < ws -> 0 <= fp i < 2^16) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wr_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m pp (2 * ws) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (s + 5960) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 jsl] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdParamsA7.slide_postA F fc ra gp tp t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo sp s ws hs ph pp fh fp m)
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 s) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_slide_hash) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
Proof.
  intros RNG m F fc ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    lo sp s ws hs ph pp fh fp jsl RIMG RFR RS RSS RH RHS RP RPS LOK SP16 LOH SPH ST MI RT SSTK S0 S8 SM CWS WSR CPH CHS
    HSR PH0 PH8 HM PP0 PP8 PM HPD SHD SPD HSTK PSTK SZS SZH SZP HC HFR HW PC PFR PW CSL.
  pose proof (land7_mod8 s ltac:(lia) S8) as S7.
  assert (HL1 : Z.land ph 1 = 0).
  { change (Z.land ph 1) with (Z.land ph (Z.ones 1)). rewrite Z.land_ones by lia. change (2 ^ 1) with 2.
    clear - PH8. Z.div_mod_to_equations. lia. }
  assert (PL1 : Z.land pp 1 = 0).
  { change (Z.land pp 1) with (Z.land pp (Z.ones 1)). rewrite Z.land_ones by lia. change (2 ^ 1) with 2.
    clear - PP8. Z.div_mod_to_equations. lia. }
  unfold HIGHMEM_LO in LOH.
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in GOT, SHV.
  unfold amem_rng, HIGHMEM_LO, SHB in SM, HM, PM.
  assert (SR : 0 < s /\ s + 5968 <= 2 ^ 47) by (clear - S0 SM; lia).
  assert (HR : 0 < ph /\ ph + 2 * hs <= 2 ^ 47) by (clear - PH0 HM; lia).
  assert (PR : 0 < pp /\ pp + 2 * ws <= 2 ^ 47) by (clear - PP0 PM; lia).
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  unfold shz0 in SZS, SZH, SZP. rewrite (nshz_al s 5968) in SZS by (clear - S0 S8; Z.div_mod_to_equations; lia).
  change (Z.to_nat (5968 / 8)) with 746%nat in SZS.
  unfold shadow_of in SZS, SZH, SZP, RSS, RHS, RPS. unfold SHB in SZS, SZH, SZP, RSS, RHS, RPS, SHV.
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  set (NH := nshz ph (2 * hs)) in *.
  assert (HNH : Z.of_nat NH = (2 * hs + 7) / 8).
  { subst NH. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. clear - PH0 PH8 HSR HR.
    rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
  set (NP := nshz pp (2 * ws)) in *.
  assert (HNP : Z.of_nat NP = (2 * ws + 7) / 8).
  { subst NP. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. clear - PP0 PP8 WSR PR.
    rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
  set (SVS := Z.shiftr s 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr s 3 + 2147450880)) by reflexivity. clearbody SVS.
  set (SVH := Z.shiftr ph 3 + 2147450880) in *.
  assert (ESVH : id (SVH = Z.shiftr ph 3 + 2147450880)) by reflexivity. clearbody SVH.
  set (SVP := Z.shiftr pp 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pp 3 + 2147450880)) by reflexivity. clearbody SVP.
  assert (SVSB : 2147450880 <= SVS /\ SVS + 746 <= 17594333495296)
    by (unfold id in ESVS; rewrite ESVS, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - SR;
        Z.div_mod_to_equations; lia).
  assert (SVHB : 2147450880 <= SVH /\ SVH + Z.of_nat NH <= 17594333495296)
    by (rewrite HNH; unfold id in ESVH; rewrite ESVH, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - HR HSR;
        Z.div_mod_to_equations; lia).
  assert (SVPB : 2147450880 <= SVP /\ SVP + Z.of_nat NP <= 17594333495296)
    by (rewrite HNP; unfold id in ESVP; rewrite ESVP, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - PR WSR;
        Z.div_mod_to_equations; lia).
  assert (DJH : ph + 2 * hs <= SVH \/ SVH + Z.of_nat NH <= ph) by (clear - HM SVHB; lia).
  assert (DJP : pp + 2 * ws <= SVP \/ SVP + Z.of_nat NP <= pp) by (clear - PM SVPB; lia).
  assert (DJSH : ph + 2 * hs <= SVS \/ SVS + 746 <= ph) by (clear - HM SVSB; lia).
  assert (DJPH : ph + 2 * hs <= SVP \/ SVP + Z.of_nat NP <= ph) by (clear - HM SVPB; lia).
  assert (DJSP : pp + 2 * ws <= SVS \/ SVS + 746 <= pp) by (clear - PM SVSB; lia).
  assert (DJS : s + 5968 <= SVS \/ SVS + 746 <= s) by (clear - SM SVSB; lia).
  pose proof (munch_refl [(ph, ph + 2 * hs); (pp, pp + 2 * ws); (sp - 16, sp)] m) as MU.
  pose proof (wmono_refl psegsAUS m) as WM.
  pose proof (munch_refl [(sp - 16, sp)] m) as MUF.
  hide CWS. hide CPH. hide CHS. hide SZS. hide SZH. hide SZP. hide HC. hide PC. hide SM. hide HM. hide PM.
  hide HPD. hide SHD. hide SPD. hide HSTK. hide PSTK. hide SSTK. hide DJH. hide DJP. hide DJSH. hide DJPH.
  hide DJSP. hide DJS. hide CSL.
  zstep. carve_frame 16%nat ST. zstep.
  match goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) => rename mx into m0 end.
  unhide HC. unhide PC. unhide HSTK. unhide PSTK. unhide SSTK. unhide CWS. unhide CPH. unhide CHS. unhide SZS.
  pose proof (cells2_munchA _ m m0 ph hs fh HC MUF ltac:(lia) ltac:(lia)
                ltac:(intros i Hi; cbn [disjoint_from]; split; [clear - HSTK LOK Hi; lia | exact I])) as HC0.
  pose proof (cells2_munchA _ m m0 pp ws fp PC MUF ltac:(lia) ltac:(lia)
                ltac:(intros i Hi; cbn [disjoint_from]; split; [clear - PSTK LOK Hi; lia | exact I])) as PC0.
  pose proof (u8ro_transport psegsAUS _ m m0 SVS _ SZS MUF
                ltac:(cbn [disjoint_from]; rewrite repeat_length; split; [clear - SVSB LOH LOK; lia | exact I])) as SZS0.
  pose proof (ro_cells_transport psegsAUS _ m m0 _ _ CWS MUF
                ltac:(cbn [disjoint_from]; split; [cbn; clear - SSTK LOK; lia | exact I])) as CWS0.
  pose proof (ro_cells_transport psegsAUS _ m m0 _ _ CPH MUF
                ltac:(cbn [disjoint_from]; split; [cbn; clear - SSTK LOK; lia | exact I])) as CPH0.
  pose proof (ro_cells_transport psegsAUS _ m m0 _ _ CHS MUF
                ltac:(cbn [disjoint_from]; split; [cbn; clear - SSTK LOK; lia | exact I])) as CHS0.
  unhide CSL.
  pose proof (rw_cells_transport psegsAUS _ m m0 _ _ CSL MUF WM
                ltac:(cbn [disjoint_from]; split; [cbn; clear - SSTK LOK; lia | exact I])) as CSL0.
  clear HC PC SZS CWS CPH CHS CSL. hide HSTK. hide PSTK. hide SSTK. hide HC0. hide PC0. hide CSL0.
  zstep. zstep. brF_f KTa. clear KTa.
  zstep. zstep. zstep.
  zstep. zstep. zstep. sh_atx ESVS SVS s (s + 80) 10. sh_rd SZS0 10. zstep. sx0. zstep. if_false.
  zstep. zstep. zstep. sh_atx ESVS SVS s (s + 132) 16. sh_rd SZS0 16. zstep. sx0. zstep. zstep. if_false.
  zstep. zstep. zstep. sh_atx ESVS SVS s (s + 120) 15. sh_rd SZS0 15. zstep. zstep. if_false.
  zstep. zstep. zstep. zstep.
  rewrite (zx32_smallA hs) in * by lia. rewrite (zx32_smallA ws) in * by lia.
  try (rewrite (unsigned_lit hs) by lia).
  rewrite Z.shiftl_mul_pow2 by lia.
  replace (hs * 2 ^ 1 + ph) with (ph + 2 * hs) by lia.
  zstep. brF_f KTb. clear KTb.
  zstep. zstep. zstep.
  replace (0 <? ph) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (ph + 2 * hs <? 1) with false by (symmetry; apply Z.ltb_ge; lia).
  change (Z.lxor (Z.b2z true) (Z.b2z false)) with 1.
  zstep. brF_f KTc. clear KTc.
  zstep. rewrite HL1. zstep. zstep. zstep.
  replace (hs * 2 ^ 1 + ph + -2) with (ph + 2 * (hs - 1)) by lia.
  unhide SZH. unhide SZP. unhide HC0. unhide PC0.
  pose proof (u8ro_transport psegsAUS _ m m0 SVH _ SZH MUF
                ltac:(cbn [disjoint_from]; rewrite repeat_length; split; [clear - SVHB LOH LOK; lia | exact I])) as SZH0.
  pose proof (u8ro_transport psegsAUS _ m m0 SVP _ SZP MUF
                ltac:(cbn [disjoint_from]; rewrite repeat_length; split; [clear - SVPB LOH LOK; lia | exact I])) as SZP0.
  pose proof HW as HW0. pose proof PW as PW0.
  unhide DJH.
  eapply (ash_loop1 (Z.to_nat hs) RNG _ m0 m0 F fc ra (Z_to_bv 64 (sp + -16)) gp tp _ _ t2 s0 s1
            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 s ws hs ph hs SVH NH fh eq_refl ltac:(lia) HSR ltac:(lia)
            PH0 PH8 ltac:(lia) RH RHS ESVH HNH DJH SZH0 HFR MI (munch_refl _ m0) (wmono_refl psegsAUS m0) HW0
            (slide_cells_noneA m0 ph hs ws fh HC0)).
  intros m1 b0 b1' b1 b4 b5 b6 b7 MI1 MU1 WM1 HC1.
  unhide DJSH. unhide SHD. unhide DJPH. unhide HPD. unhide HSTK.
  pose proof (u8ro_transport psegsAUS _ m0 m1 SVS _ SZS0 MU1
                ltac:(cbn [disjoint_from]; rewrite repeat_length; split; [clear - DJSH; lia | exact I])) as SZS1.
  pose proof (ro_cells_transport psegsAUS _ m0 m1 _ _ CPH0 MU1
                ltac:(cbn [disjoint_from]; split; [cbn; clear - SHD; lia | exact I])) as CPH1.
  pose proof (u8ro_transport psegsAUS _ m0 m1 SVP _ SZP0 MU1
                ltac:(cbn [disjoint_from]; rewrite repeat_length; split; [clear - DJPH; lia | exact I])) as SZP1.
  pose proof (cells2_munchA _ m0 m1 pp ws fp PC0 MU1 ltac:(lia) ltac:(lia)
                ltac:(intros i Hi; cbn [disjoint_from]; split; [clear - HPD Hi; lia | exact I])) as PC1.
  pose proof (wr_at_transport psegsAUS m0 m1 _ _ PW0 WM1) as PW1.
  pose proof (rw_cells_transport psegsAUS _ m0 m1 _ _ FR MU1 WM1
                ltac:(cbn [disjoint_from]; split; [cbn; clear - HSTK LOK; lia | exact I])) as FR1.
  pose proof (stk_transport_disjoint psegsAUS _ m0 m1 lo (sp + -16) ST MU1 WM1
                ltac:(cbn [disjoint_from]; split; [clear - HSTK LOK; lia | exact I])) as ST1.
  unhide CSL0.
  pose proof (rw_cells_transport psegsAUS _ m0 m1 _ _ CSL0 MU1 WM1
                ltac:(cbn [disjoint_from]; split; [cbn; clear - SHD; lia | exact I])) as CSL1.
  clear FR ST SZS0 CPH0 SZP0 PC0 PW0 CSL0. rename FR1 into FR. rename ST1 into ST.
  hide DJSH. hide SHD. hide DJPH. hide HSTK. hide CSL1.
  zstep. zstep. zstep. sh_atx ESVS SVS s (s + 112) 14. sh_rd SZS1 14. zstep. zstep. if_false.
  zstep. zstep. zstep.
  rewrite Z.shiftl_mul_pow2 by lia. replace (ws * 2 ^ 1 + pp) with (pp + 2 * ws) by lia.
  zstep. brF_f KTd. clear KTd.
  zstep. zstep. zstep.
  replace (0 <? pp) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (pp + 2 * ws <? 1) with false by (symmetry; apply Z.ltb_ge; lia).
  change (Z.lxor (Z.b2z true) (Z.b2z false)) with 1.
  zstep. brF_f KTe. clear KTe.
  zstep. rewrite PL1. zstep. zstep. zstep. zstep.
  replace (ws * 2 ^ 1 + pp + -2) with (pp + 2 * (ws - 1)) by lia.
  unhide DJP.
  eapply (ash_loop2 (Z.to_nat ws) RNG _ m1 m1 F fc ra (Z_to_bv 64 (sp + -16)) gp tp _ _ t2 s0 s1
            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 s ws pp ws SVP NP fp eq_refl ltac:(lia) ltac:(lia)
            PP0 PP8 ltac:(lia) RP RPS ESVP HNP DJP SZP1 PFR MI1 (munch_refl _ m1) (wmono_refl psegsAUS m1) PW1
            (slide_cells_noneA m1 pp ws ws fp PC1)).
  intros m2 c0 c0' c1 c4 c5 c6 c7 MI2 MU2 WM2 PC2.
  unhide PSTK. unhide SPD. unhide DJSP. unhide CSL1.
  pose proof (rw_cells_transport psegsAUS _ m1 m2 _ _ FR MU2 WM2
                ltac:(cbn [disjoint_from]; split; [cbn; clear - PSTK LOK; lia | exact I])) as FR2.
  pose proof (stk_transport_disjoint psegsAUS _ m1 m2 lo (sp + -16) ST MU2 WM2
                ltac:(cbn [disjoint_from]; split; [clear - PSTK LOK; lia | exact I])) as ST2.
  pose proof (cells2_munchA _ m1 m2 ph hs _ HC1 MU2 ltac:(lia) ltac:(lia)
                ltac:(intros i Hi; cbn [disjoint_from]; split; [clear - HPD Hi; lia | exact I])) as HC2.
  pose proof (u8ro_transport psegsAUS _ m1 m2 SVS _ SZS1 MU2
                ltac:(cbn [disjoint_from]; rewrite repeat_length; split; [clear - DJSP; lia | exact I])) as SZS2.
  pose proof (rw_cells_transport psegsAUS _ m1 m2 _ _ CSL1 MU2 WM2
                ltac:(cbn [disjoint_from]; split; [cbn; clear - SPD; lia | exact I])) as CSL2.
  clear FR ST SZS1 CSL1. rename FR2 into FR. rename ST2 into ST.
  zstep. zstep. zstep. zstep. zstep. sh_atx ESVS SVS s (s + 5960) 745. sh_rd SZS2 745. zstep. sx0.
  zstep. if_false. zstep.
  assert (MUA : munch [(ph, ph + 2 * hs); (pp, pp + 2 * ws); (sp - 16, sp); (s + 5960, s + 5964)] m m2).
  { apply (munch_trans _ m m0 m2).
    - eapply munch_weaken; [|exact MUF]. intros x Hx. cbn [outside] in Hx |- *. clear - Hx. tauto.
    - apply (munch_trans _ m0 m1 m2).
      + eapply munch_weaken; [|exact MU1]. intros x Hx. cbn [outside] in Hx |- *. clear - Hx. tauto.
      + eapply munch_weaken; [|exact MU2]. intros x Hx. cbn [outside] in Hx |- *. clear - Hx. tauto. }
  assert (WMA : wmono psegsAUS m m2) by exact (wmono_trans psegsAUS m m0 m2 WM (wmono_trans psegsAUS m0 m1 m2 WM1 WM2)).
  clear MU2 WM2 SZS2.
  pose proof (munch_refl [(s + 5960, s + 5964)] m2) as MU3.
  unhide SSTK.
  hide DJSP. hide DJP. hide DJH. hide PSTK. hide SPD. hide HPD.
  zstep.
  unhide SHD. unhide DJS. unhide DJSP. unhide DJP. unhide DJH. unhide PSTK. unhide SPD. unhide HPD.
  match goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) => rename mx into m3 end.
  pose proof (cells2_munchA _ m2 m3 ph hs _ HC2 MU3 ltac:(lia) ltac:(lia)
                ltac:(intros i Hi; cbn [disjoint_from]; split; [clear - SHD Hi; lia | exact I])) as HC3.
  pose proof (cells2_munchA _ m2 m3 pp ws _ PC2 MU3 ltac:(lia) ltac:(lia)
                ltac:(intros i Hi; cbn [disjoint_from]; split; [clear - SPD Hi; lia | exact I])) as PC3.
  zstep. zstep. release_frame FR ST sp. zstep. apply evtF_done.
  try (match goal with |- context [Z_to_bv 64 (?a + 16)] => replace (a + 16) with sp by lia end).
  unfold slide_postA. do 11 eexists. split; [reflexivity|].
  split; [exact MUA|]. split; [exact WMA|]. split; [eassumption|]. split; [exact ST|].
  split; [exact HC3|]. split; [exact PC3 | exact CSL2].
Qed.
End Walk.
