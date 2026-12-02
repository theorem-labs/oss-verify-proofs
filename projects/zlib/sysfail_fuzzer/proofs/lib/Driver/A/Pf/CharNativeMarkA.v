(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipStackCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzPutcWalkP.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require SeqExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzWKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).


Section Mark.
  Context {rc : runConstT}.
  Variables (R : footprint) (Q : machine_state -> Prop) (sp lo : Z)
    (m : mem) (F : bvmap 5 word) (fc : bv 32).
  Variables x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
      x23 x24 x25 x26 x27 x28 x29 x30 x31 : word.
  Local Notation ev M pc regs := (evtF psegsAS R Q (MS regs F pc fc None M (seg_rom psegsAS))).
  Local Notation pc ofs := (wz (addr! (AddrAS.f_gzputc + ofs))).


  Lemma record_frame (top fb:Z) old :
    0<=top -> top+24<2^47 -> top mod 8=0 -> mem_inv psegsAS m ->
    rw_cells psegsAS m (top+16) [C8 old] -> rng R (top+16) 8 -> rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) ->
    (forall m',rw_cells psegsAS m' (top+16) [C8 (wz fb)] -> munch [(top+16,top+24)] m m' ->
       wmono psegsAS m m' -> mem_inv psegsAS m' -> ev m' (pc 160) (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz top) x10 x11 x12
      x13 x14 x15 x16 x17 x18 x19 x20 (wz fb) x22
      x23 x24 x25 x26 x27 x28 x29 x30 x31)) ->
    ev m (pc 156) (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz top) x10 x11 x12
      x13 x14 x15 x16 x17 x18 x19 x20 (wz fb) x22
      x23 x24 x25 x26 x27 x28 x29 x30 x31).
  Proof.
    intros LOW HIGH AL MI PTR RF RI K.
    pose proof (munch_refl [(top+16,top+24)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    zstep. eapply K;eassumption.
  Qed.

  Lemma live_header (fb:Z) (w0 w1 w2:word):
    0<=fb -> fb+24<2^47 -> fb mod 8=0 -> mem_inv psegsAS m ->
    rw_cells psegsAS m fb [C8 w0;C8 w1;C8 w2] -> rng R fb 24 -> rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) ->
    (forall m',rw_cells psegsAS m' fb [C8 (wz 0x41b58ab3);C8 (wz 0x1f27b);C8 (wz AddrAS.f_gzputc)] ->
       munch [(fb,fb+24)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> ev m' (pc 208)
       (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 1) (wz 0x1f27b) (wz AddrAS.f_gzputc) (wz (-13)) x14 x15 x16 x17 x18 x19 x20 (wz fb) (wz (Z.shiftr fb 3))
      x23 x24 x25 x26 x27 x28 x29 x30 x31)) ->
    ev m (pc 160) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      x13 x14 x15 x16 x17 x18 x19 x20 (wz fb) x22
      x23 x24 x25 x26 x27 x28 x29 x30 x31).
  Proof.
    intros LOW HIGH AL MI CELLS RF RI K.
    pose proof (munch_refl [(fb,fb+24)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    do 12 zstep. eapply K;eassumption.
  Qed.

  Lemma live_shadow (fb:Z) (b0 b1 b2 b3 b4 b5 b6 b7:byte):
    0<=fb<2^47 -> 0<=shadow_of fb -> shadow_of fb+8<2^47 -> mem_inv psegsAS m ->
    rw_cells psegsAS m (shadow_of fb) [C1 b0;C1 b1;C1 b2;C1 b3;C1 b4;C1 b5;C1 b6;C1 b7] ->
    rng R (shadow_of fb) 8 -> rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) ->
    (forall m',rw_cells psegsAS m' (shadow_of fb) (map (fun z => C1 (Z_to_bv 8 z)) [241;241;241;241;1;243;243;243]) ->
        munch [(shadow_of fb,shadow_of fb+8)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
        ev m' (pc 248) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (-15)) x11 x12 (wz (-13)) x14 x15 x16 x17 x18 x19 x20 x21 (wz (shadow_of fb)) (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31)) ->
    ev m (pc 208) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 1) x11 x12 (wz (-13)) x14 x15 x16 x17 x18 x19 x20 x21 (wz (Z.shiftr fb 3)) (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31).
  Proof.
    intros B LOW HIGH MI CELLS RF RI K.
    set (shadow:=shadow_of fb) in *. pose proof (munch_refl [(shadow,shadow+8)] m) as MU.
    pose proof (wmono_refl psegsAS m) as WM. zstep. change (Z.shiftr fb 3 + SHB) with shadow. zstep.
    let push v k := zstep;
      lazymatch goal with
      | |- evtF ?segs _ _ (MS _ _ _ _ _ (write_to_mem ?mm _ ?bs) _) =>
        let Cnew := fresh "Cnew" in let SOK := fresh "SOK" in
        pose proof (rw_cells_write segs mm shadow _ k _ (C1 (Z_to_bv 8 (bv_unsigned (wz v)))) CELLS eq_refl eq_refl I) as Cnew;
        pose proof (rw_cells_store_ok segs mm shadow _ k _ 1%nat CELLS eq_refl eq_refl) as SOK;
        change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (wz v))))) with bs in Cnew;
        clear CELLS; store_done; try clear SOK; cbn [cell_upd csize Nat.eqb Nat.sub] in Cnew; rename Cnew into CELLS
      end in push (-13) 5%nat; push (-13) 6%nat; push (-13) 7%nat; zstep;
      push (-15) 0%nat; push (-15) 1%nat; push (-15) 2%nat; push (-15) 3%nat.
    replace (Z_to_bv 8 (bv_unsigned (wz (-13)))) with (Z_to_bv 8 243) in CELLS by (apply bv_eq;reflexivity).
    replace (Z_to_bv 8 (bv_unsigned (wz (-15)))) with (Z_to_bv 8 241) in CELLS by (apply bv_eq;reflexivity).
    eapply K;eassumption.
  Qed.
End Mark.

Section Setup.
  Context {rc : runConstT}.
  Variables (R : footprint) (Q : machine_state -> Prop) (sp lo : Z)
    (m : mem) (F : bvmap 5 word) (fc : bv 32).
  Variables x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
      x23 x24 x25 x26 x27 x28 x29 x30 x31 : word.
  Local Notation ev M pc regs := (evtF psegsAS R Q (MS regs F pc fc None M (seg_rom psegsAS))).
  Local Notation pc ofs := (wz (addr! (AddrAS.f_gzputc + ofs))).


  Lemma open_frame (top fb:Z) (slot w0 w1 w2:word) (b0 b1 b2 b3 b4 b5 b6 b7:byte) :
    0<=top -> top+24<2^47 -> top mod 8=0 -> 0<=fb -> fb+64<2^47 -> fb mod 8=0 ->
    0<=shadow_of fb -> shadow_of fb+8<2^47 ->
    (fb+64<=top+16 \/ top+24<=fb) ->
    (shadow_of fb+8<=top+16 \/ top+24<=shadow_of fb) ->
    (shadow_of fb+8<=fb \/ fb+64<=shadow_of fb) ->
    mem_inv psegsAS m -> rw_cells psegsAS m (top+16) [C8 slot] -> rw_cells psegsAS m fb [C8 w0;C8 w1;C8 w2] ->
    rw_cells psegsAS m (shadow_of fb) [C1 b0;C1 b1;C1 b2;C1 b3;C1 b4;C1 b5;C1 b6;C1 b7] ->
    rng R (top+16) 8 -> rng R fb 24 -> rng R (shadow_of fb) 8 -> rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) ->
    (forall m', mem_inv psegsAS m' -> wmono psegsAS m m' ->
      munch [(top+16,top+24);(fb,fb+24);(shadow_of fb,shadow_of fb+8)] m m' ->
      rw_cells psegsAS m' (top+16) [C8 (wz fb)] ->
      rw_cells psegsAS m' fb [C8 (wz 0x41b58ab3);C8 (wz 0x1f27b);C8 (wz AddrAS.f_gzputc)] ->
      rw_cells psegsAS m' (shadow_of fb) (map (fun z=>C1 (Z_to_bv 8 z)) [241;241;241;241;1;243;243;243]) ->
      ev m' (pc 248) (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz top) (wz (-15)) (wz 0x1f27b) (wz AddrAS.f_gzputc) (wz (-13)) x14 x15 x16 x17 x18 x19 x20 (wz fb) (wz (shadow_of fb)) (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31)) ->
    ev m (pc 156) (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz top) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz fb) x22 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31).
  Proof.
    intros TL TH TA FL FH FA SL SH FT ST SF IM PTR HEAD SHADOW RP RH RS RI K.
    eapply record_frame;try eassumption.
    intros m1 P1 M1 W1 I1.
    assert (H0 : rw_cells psegsAS m1 fb [C8 w0;C8 w1;C8 w2]) by
      (eapply rw_cells_transport;[exact HEAD|exact M1|exact W1|cbn [disjoint_from fst snd cells_size csize];lia]).
    eapply live_header;try solve [eassumption|lia].
    intros m2 H2 M2 W2 I2.
    assert (S0 : rw_cells psegsAS m2 (shadow_of fb) [C1 b0;C1 b1;C1 b2;C1 b3;C1 b4;C1 b5;C1 b6;C1 b7]).
    { eapply rw_cells_transport;[|exact M2|exact W2|cbn [disjoint_from fst snd cells_size csize];lia].
      eapply rw_cells_transport;[exact SHADOW|exact M1|exact W1|cbn [disjoint_from fst snd cells_size csize];lia]. }
    eapply live_shadow;try solve [eassumption|lia].
    intros m3 S3 M3 W3 I3. eapply K;try eassumption.
    - exact (wmono_trans psegsAS m m2 m3 (wmono_trans psegsAS m m1 m2 W1 W2) W3).
    - intros a OUT. cbn [outside fst snd] in OUT. rewrite M3, M2, M1;cbn [outside fst snd];tauto.
    - eapply rw_cells_transport;[|exact M3|exact W3|cbn [disjoint_from fst snd cells_size csize];lia].
      eapply rw_cells_transport;[exact P1|exact M2|exact W2|cbn [disjoint_from fst snd cells_size csize];lia].
    - eapply rw_cells_transport;[exact H2|exact M3|exact W3|cbn [disjoint_from fst snd cells_size csize];lia].
  Qed.
End Setup.

Section Mapped.
  Context {rc : runConstT}.
  Variables (R : footprint) (Q : machine_state -> Prop) (sp lo : Z)
    (m : mem) (F : bvmap 5 word) (fc : bv 32).
  Variables x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
      x23 x24 x25 x26 x27 x28 x29 x30 x31 : word.
  Local Notation ev M pc regs := (evtF psegsAS R Q (MS regs F pc fc None M (seg_rom psegsAS))).
  Local Notation pc ofs := (wz (addr! (AddrAS.f_gzputc + ofs))).


  Lemma from_mapped (top fb:Z)  :
    0<=top -> top+24<2^47 -> top mod 8=0 -> 0<=fb -> fb+64<2^47 -> fb mod 8=0 ->
    0<=shadow_of fb -> shadow_of fb+8<2^47 ->
    (fb+64<=top+16 \/ top+24<=fb) ->
    (shadow_of fb+8<=top+16 \/ top+24<=shadow_of fb) ->
    (shadow_of fb+8<=fb \/ fb+64<=shadow_of fb) ->
    mem_inv psegsAS m -> stk psegsAS m (top+16) (top+24) -> stk psegsAS m fb (fb+24) ->
    stk psegsAS m (shadow_of fb) (shadow_of fb+8) ->
    rng R (top+16) 8 -> rng R fb 24 -> rng R (shadow_of fb) 8 -> rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) ->
    (forall m', mem_inv psegsAS m' -> wmono psegsAS m m' ->
      munch [(top+16,top+24);(fb,fb+24);(shadow_of fb,shadow_of fb+8)] m m' ->
      rw_cells psegsAS m' (top+16) [C8 (wz fb)] ->
      rw_cells psegsAS m' fb [C8 (wz 0x41b58ab3);C8 (wz 0x1f27b);C8 (wz AddrAS.f_gzputc)] ->
      rw_cells psegsAS m' (shadow_of fb) (map (fun z=>C1 (Z_to_bv 8 z)) [241;241;241;241;1;243;243;243]) ->
      ev m' (pc 248) (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz top) (wz (-15)) (wz 0x1f27b) (wz AddrAS.f_gzputc) (wz (-13)) x14 x15 x16 x17 x18 x19 x20 (wz fb) (wz (shadow_of fb)) (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31)) ->
    ev m (pc 156) (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz top) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz fb) x22 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31).
  Proof.
    intros TL TH TA FL FH FA SL SH FT ST SF MI PTR HEAD SHADOW RP RH RS RI K.
    destruct (GzipStackCells.range_word psegsAS m (top+16) (top+24) (top+16) PTR ltac:(lia) ltac:(lia)) as [old P].
    destruct (GzipStackCells.range_header psegsAS m fb (fb+24) fb HEAD ltac:(lia) ltac:(lia)) as (w0 & w1 & w2 & H).
    destruct (GzipStackCells.shadow_bytes psegsAS m (shadow_of fb) (shadow_of fb+8) (shadow_of fb) SHADOW
                ltac:(lia) ltac:(lia)) as (b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & S).
    eapply open_frame;eassumption.
  Qed.
End Mapped.
