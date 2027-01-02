(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzPutcWalkP.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require SeqExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzWKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).


Section Retire.
  Context {rc : runConstT}.
  Variables (R : footprint) (Q : machine_state -> Prop) (sp lo : Z)
    (m : mem) (F : bvmap 5 word) (fc : bv 32).
  Variables x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
      x23 x24 x25 x26 x27 x28 x29 x30 x31 : word.
  Local Notation ev M pc regs := (evtF psegsAUS R Q (MS regs F pc fc None M (seg_rom psegsAUS))).
  Local Notation pc ofs := (wz (addr! (AddrAUS.f_gzputc + ofs))).


  Lemma real_clear (shadow:Z) (b0 b1 b2 b3 b4 b5 b6 b7:byte):
    0<=shadow -> shadow+8<2^47 -> mem_inv psegsAUS m ->
    rw_cells psegsAUS m shadow [C1 b0;C1 b1;C1 b2;C1 b3;C1 b4;C1 b5;C1 b6;C1 b7] ->
    rng R shadow 8 -> rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
    (forall m',rw_cells psegsAUS m' shadow (repeat (C1 (Z_to_bv 8 0)) 8) ->
       munch [(shadow,shadow+8)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       ev m' (pc 0x378) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz shadow)
      x23 x24 x25 x26 x27 x28 x29 x30 x31)) ->
    ev m (pc 0x358) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz shadow)
      x23 x24 x25 x26 x27 x28 x29 x30 x31).
  Proof.
    intros LOW HIGH MI CELLS RF RI K.
    pose proof (munch_refl [(shadow,shadow+8)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    do 8 zstep. eapply K;eassumption.
  Qed.

  Lemma fake_poison (shadow:Z) (b0 b1 b2 b3 b4 b5 b6 b7:byte):
    0<=shadow -> shadow+8<2^47 -> mem_inv psegsAUS m ->
    rw_cells psegsAUS m shadow [C1 b0;C1 b1;C1 b2;C1 b3;C1 b4;C1 b5;C1 b6;C1 b7] ->
    rng R shadow 8 -> rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
    (forall m',rw_cells psegsAUS m' shadow (repeat (C1 (Z_to_bv 8 245)) 8) ->
       munch [(shadow,shadow+8)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       ev m' (pc 0x30c) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz (-11)) x12
      x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz shadow)
      x23 x24 x25 x26 x27 x28 x29 x30 x31)) ->
    ev m (pc 0x2e8) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz shadow)
      x23 x24 x25 x26 x27 x28 x29 x30 x31).
  Proof.
    intros LOW HIGH MI CELLS RF RI K.
    pose proof (munch_refl [(shadow,shadow+8)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    zstep.
    let push k := zstep;
      lazymatch goal with
      | |- evtF ?segs _ _ (MS _ _ _ _ _ (write_to_mem ?mm _ ?bs) _) =>
        let Cnew := fresh "Cnew" in let SOK := fresh "SOK" in
        pose proof (rw_cells_write segs mm shadow _ k _ (C1 (Z_to_bv 8 (bv_unsigned (wz (-11))))) CELLS eq_refl eq_refl I) as Cnew;
        pose proof (rw_cells_store_ok segs mm shadow _ k _ 1%nat CELLS eq_refl eq_refl) as SOK;
        change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (wz (-11)))))) with bs in Cnew;
        clear CELLS; store_done; try clear SOK; cbn [cell_upd csize Nat.eqb Nat.sub] in Cnew; rename Cnew into CELLS
      end in push 4%nat; push 5%nat; push 6%nat; push 7%nat; push 0%nat; push 1%nat; push 2%nat; push 3%nat.
    replace (Z_to_bv 8 (bv_unsigned (wz (-11)))) with (Z_to_bv 8 245) in CELLS by (apply bv_eq;reflexivity). eapply K;eassumption.
  Qed.

  Lemma free_slot (fb flag:Z) (v:byte):
    0<=fb -> fb+64<2^47 -> 0<=flag<2^47 -> mem_inv psegsAUS m ->
    rw_cells psegsAUS m (fb+56) [C8 (wz flag)] -> rw_cells psegsAUS m flag [C1 v] ->
    rng R (fb+56) 8 -> rng R flag 1 -> rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
    (forall m',rw_cells psegsAUS m' flag [C1 (Z_to_bv 8 0)] ->
       munch [(flag,flag+1)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       ev m' (pc 0x378) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz flag) x12
      x13 x14 x15 x16 x17 (wz fb) x19 x20 x21 x22
      x23 x24 x25 x26 x27 x28 x29 x30 x31)) ->
    ev m (pc 0x30c) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      x13 x14 x15 x16 x17 (wz fb) x19 x20 x21 x22
      x23 x24 x25 x26 x27 x28 x29 x30 x31).
  Proof.
    intros LO HI FL MI SLOT BYTE RF RG RI K.
    pose proof (munch_refl [(flag,flag+1)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    do 3 zstep. eapply K;eassumption.
  Qed.
  Lemma invalidate_frame (from_write:bool) (fb fake shadow:Z) (word0:word) (b0 b1 b2 b3 b4 b5 b6 b7:byte):
    0<=fb -> fb+64<2^47 -> 0<=shadow -> shadow+8<2^47 -> (fb+64<=shadow \/ shadow+8<=fb) ->
    (fake=0 \/ 0<fake<2^47) -> mem_inv psegsAUS m -> rw_cells psegsAUS m fb [C8 word0] ->
    rw_cells psegsAUS m shadow [C1 b0;C1 b1;C1 b2;C1 b3;C1 b4;C1 b5;C1 b6;C1 b7] -> rng R fb 8 -> rng R shadow 8 ->
    rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
    (fake<>0 -> forall m' v,rw_cells psegsAUS m' shadow [C1 b0;C1 b1;C1 b2;C1 b3;C1 (Z_to_bv 8 248);C1 b5;C1 b6;C1 b7] ->
       rw_cells psegsAUS m' fb [C8 (wz 0x45e0360e)] ->
       munch [(fb,fb+8);(shadow+4,shadow+5)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       ev m' (pc 0x2e8) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 v x12
      x13 x14 x15 x16 x17 (wz fake) x19 x20 (wz fb) (wz shadow)
      x23 x24 x25 x26 x27 x28 x29 x30 x31)) ->
    (fake=0 -> forall m' v,rw_cells psegsAUS m' shadow [C1 b0;C1 b1;C1 b2;C1 b3;C1 (Z_to_bv 8 248);C1 b5;C1 b6;C1 b7] ->
       rw_cells psegsAUS m' fb [C8 (wz 0x45e0360e)] ->
       munch [(fb,fb+8);(shadow+4,shadow+5)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       ev m' (pc 0x358) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 v x12
      x13 x14 x15 x16 x17 (wz fake) x19 x20 (wz fb) (wz shadow)
      x23 x24 x25 x26 x27 x28 x29 x30 x31)) ->
    ev m (if from_write then pc 0x340 else pc 0x2d0) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      x13 x14 x15 x16 x17 (wz fake) x19 x20 (wz fb) (wz shadow)
      x23 x24 x25 x26 x27 x28 x29 x30 x31).
  Proof.
    intros FB FH SH HIGH SEP FAKE MI HEAD CELLS FPF FPS RI POISON CLEAR.
    pose proof (munch_refl [(fb,fb+8);(shadow+4,shadow+5)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    destruct from_write;do 2 zstep.
    all: lazymatch goal with
    | |- evtF ?segs _ _ (MS _ _ _ _ _ (write_to_mem ?mm _ ?bs) _) =>
      pose proof (rw_cells_write segs mm shadow _ 4%nat _ (C1 (Z_to_bv 8 (bv_unsigned (wz (-8))))) CELLS eq_refl eq_refl I) as CS;
      pose proof (rw_cells_store_ok segs mm shadow _ 4%nat _ 1%nat CELLS eq_refl eq_refl) as SOK;
      change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (wz (-8)))))) with bs in CS;
      clear CELLS;store_done;try clear SOK;cbn [cell_upd csize Nat.eqb Nat.sub] in CS;
      replace (Z_to_bv 8 (bv_unsigned (wz (-8)))) with (Z_to_bv 8 248) in CS by (apply bv_eq;reflexivity)
    end.
    all: do 4 zstep;destruct (Z.eq_dec fake 0) as [E|E].
    - brF_f B. eapply CLEAR;eassumption.
    - brF_t B. eapply POISON;eassumption.
    - brF_t B. eapply CLEAR;eassumption.
    - brF_f B. eapply POISON;eassumption.
  Qed.
End Retire.

Section Restore.
  Context {rc : runConstT}.
  Variables (R : footprint) (Q : machine_state -> Prop) (sp lo : Z)
    (m : mem) (F : bvmap 5 word) (fc : bv 32).
  Variables x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
      x23 x24 x25 x26 x27 x28 x29 x30 x31 : word.
  Local Notation ev M pc regs := (evtF psegsAUS R Q (MS regs F pc fc None M (seg_rom psegsAUS))).
  Local Notation pc ofs := (wz (addr! (AddrAUS.f_gzputc + ofs))).


  Lemma return_saved (sra ss0 ss1 ss2 ss3 ss4 ss5 ss6 ss7:word) :
    96<=sp<2^47 -> mem_inv psegsAUS m -> rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
    rng R (sp-96) 96 ->
    rw_cells psegsAUS m (sp-72) [C8 ss7;C8 ss6;C8 ss5;C8 ss4;C8 ss3;C8 ss2;C8 ss1;C8 ss0;C8 sra] ->
    ev m (ret_pc sra) (mkR sra (wz sp) x3 x4 x5 x6 x7 ss0 ss1 x10 x11 x12 x13 x14 x15 x16 x17
      ss2 ss3 ss4 ss5 ss6 ss7 x24 x25 x26 x27 x28 x29 x30 x31) ->
    ev m (pc 0x378) (mkR x1 x2 x3 x4 x5 x6 x7 (wz sp) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
      x23 x24 x25 x26 x27 x28 x29 x30 x31).
  Proof.
    intros RANGE MI RI RS SAVE K.
    let read k off w :=
      let H:=fresh "READ" in
      assert (H:ov_read_bytes psegsAUS m (wz (sp+off)) 8=Some (le8 w)) by
        (eapply (rw_cells_read_at psegsAUS m (sp-72) _ k (C8 w) 8 _ SAVE);[reflexivity|reflexivity|unfold wa;f_equal;cbn;lia])
    in read 64%nat (-8) sra;read 56%nat (-16) ss0;read 48%nat (-24) ss1;read 40%nat (-32) ss2;
      read 32%nat (-40) ss3;read 24%nat (-48) ss4;read 16%nat (-56) ss5;read 8%nat (-64) ss6;read 0%nat (-72) ss7.
    do 12 zstep. exact K.
  Qed.
End Restore.

Section Return.
  Context {rc : runConstT}.
  Variables (R : footprint) (Q : machine_state -> Prop) (sp lo : Z)
    (m : mem) (F : bvmap 5 word) (fc : bv 32).
  Variables x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
      x23 x24 x25 x26 x27 x28 x29 x30 x31 : word.
  Local Notation ev M pc regs := (evtF psegsAUS R Q (MS regs F pc fc None M (seg_rom psegsAUS))).
  Local Notation pc ofs := (wz (addr! (AddrAUS.f_gzputc + ofs))).


  Lemma close_frame (from_write:bool) (fb fake sh flag:Z) head b0 b1 b2 b3 b4 b5 b6 b7
      (sra ss0 ss1 ss2 ss3 ss4 ss5 ss6 ss7:word) :
    let W:=[(fb,fb+8);(sh,sh+8)]++(if fake=?0 then [] else [(flag,flag+1)]) in
    96<=sp<2^47 -> 0<=fb -> fb+64<=sp-72 -> 0<=sh -> sh+8<=sp-72 ->
    (fb+64<=sh \/ sh+8<=fb) -> (fake=0 \/ (fake=fb /\ 0<fb)) ->
    mem_inv psegsAUS m -> rng R (sp-96) 96 -> rng R fb 64 -> rng R sh 8 -> rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
    rw_cells psegsAUS m (sp-72) [C8 ss7;C8 ss6;C8 ss5;C8 ss4;C8 ss3;C8 ss2;C8 ss1;C8 ss0;C8 sra] ->
    rw_cells psegsAUS m fb [C8 head] -> rw_cells psegsAUS m sh [C1 b0;C1 b1;C1 b2;C1 b3;C1 b4;C1 b5;C1 b6;C1 b7] ->
    (fake<>0 -> 0<=flag<fb /\ (flag+1<=sh \/ sh+8<=flag) /\ rng R flag 1 /\ rw_cells psegsAUS m (fb+56) [C8 (wz flag)]
      /\ exists b,rw_cells psegsAUS m flag [C1 b]) ->
    (forall m' v,mem_inv psegsAUS m' -> wmono psegsAUS m m' -> munch W m m' ->
      rw_cells psegsAUS m' fb [C8 (wz 0x45e0360e)] ->
      rw_cells psegsAUS m' sh (repeat (C1 (Z_to_bv 8 (if fake=?0 then 0 else 245))) 8) ->
      (fake<>0 -> rw_cells psegsAUS m' flag [C1 (Z_to_bv 8 0)]) ->
      ev m' (ret_pc sra) (mkR sra (wz sp) x3 x4 x5 x6 x7 ss0 ss1 x10 v x12 x13 x14 x15 x16 x17 ss2 ss3 ss4 ss5 ss6 ss7 x24 x25 x26 x27 x28 x29 x30 x31)) ->
    ev m (if from_write then pc 0x340 else pc 0x2d0) (mkR x1 x2 x3 x4 x5 x6 x7 (wz sp) x9 x10 x11 x12 x13 x14 x15 x16 x17 (wz fake) x19 x20 (wz fb) (wz sh) x23 x24 x25 x26 x27 x28 x29 x30 x31).
  Proof.
    cbv zeta. intros SP FB FHI SH SHI SEP ID MI RS RF RH RI SAVED HEAD CELLS FLAG K.
    eapply invalidate_frame;try solve [eassumption|lia|solve_rng].
    - intros NZ m1 v C1' H1 M1 W1 I1. destruct FLAG as (FLAG & FSEP & RF1 & PTR & b & B);[exact NZ|].
      assert (fake=fb) by tauto. subst fake.
      eapply fake_poison;try solve [eassumption|lia].
      intros m2 C2 M2 W2 I2.
      assert (P2:rw_cells psegsAUS m2 (fb+56) [C8 (wz flag)]).
      { eapply rw_cells_transport;[|exact M2|exact W2|cbn [disjoint_from fst snd cells_size csize];lia].
        eapply rw_cells_transport;[exact PTR|exact M1|exact W1|cbn [disjoint_from fst snd cells_size csize];lia]. }
      assert (B2:rw_cells psegsAUS m2 flag [C1 b]).
      { eapply rw_cells_transport;[|exact M2|exact W2|cbn [disjoint_from fst snd cells_size csize];lia].
        eapply rw_cells_transport;[exact B|exact M1|exact W1|cbn [disjoint_from fst snd cells_size csize];lia]. }
      eapply free_slot with (flag:=flag);try solve [eassumption|lia|solve_rng|eapply rng_sub;[exact RF|lia|lia]].
      intros m3 C3 M3 W3 I3.
      assert (E:(fb=?0)=false) by (apply Z.eqb_neq;lia). rewrite E in K. cbn [app] in K.
      assert (M:munch [(fb,fb+8);(sh,sh+8);(flag,flag+1)] m m3) by
        (intros a OUT;cbn [outside fst snd] in OUT;rewrite M3,M2,M1;cbn [outside fst snd];intuition lia).
      assert (W:wmono psegsAUS m m3) by (intros a HH;apply W3,W2,W1,HH).
      eapply return_saved;try solve [eassumption|lia].
      + eapply rw_cells_transport;[exact SAVED|exact M|exact W|cbn [disjoint_from fst snd cells_size csize];lia].
      + eapply K;try solve [eassumption|intros;assumption].
        * eapply rw_cells_transport;[|exact M3|exact W3|cbn [disjoint_from fst snd cells_size csize];lia].
          eapply rw_cells_transport;[exact H1|exact M2|exact W2|cbn [disjoint_from fst snd cells_size csize];lia].
        * eapply rw_cells_transport;[exact C2|exact M3|exact W3|cbn [disjoint_from fst snd cells_size csize repeat];lia].
    - intros EQ m1 v C1' H1 M1 W1 I1. subst fake. cbn [Z.eqb app] in K.
      eapply real_clear;try solve [eassumption|lia].
      intros m2 C2 M2 W2 I2.
      assert (M:munch [(fb,fb+8);(sh,sh+8)] m m2) by
        (intros a OUT;cbn [outside fst snd] in OUT;rewrite M2,M1;cbn [outside fst snd];intuition lia).
      assert (W:wmono psegsAUS m m2) by (intros a HH;apply W2,W1,HH).
      eapply return_saved;try solve [eassumption|lia].
      + eapply rw_cells_transport;[exact SAVED|exact M|exact W|cbn [disjoint_from fst snd cells_size csize];lia].
      + eapply K;try solve [eassumption|congruence].
        eapply rw_cells_transport;[exact H1|exact M2|exact W2|cbn [disjoint_from fst snd cells_size csize];lia].
  Qed.
End Return.
