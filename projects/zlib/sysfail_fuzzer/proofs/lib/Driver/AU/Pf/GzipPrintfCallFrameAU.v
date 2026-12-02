(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ShadowA StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipStackCells.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAUS.
Local Notation at_pc off := (wz (AddrAUS.f_gzprintf+off)).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Ltac write_shadow_byte bytes shadow v k := zstep;
  lazymatch goal with
      | |- evtF ?segs _ _ (MS _ _ _ _ _ (write_to_mem ?before _ ?data) _) =>
        let saved := fresh in let writable := fresh in
        pose proof (rw_cells_write segs before shadow _ k _ (C1 (Z_to_bv 8 (bv_unsigned (wz v))))
          bytes eq_refl eq_refl I) as saved;
        pose proof (rw_cells_store_ok segs before shadow _ k _ 1%nat bytes eq_refl eq_refl) as writable;
        change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (wz v))))) with data in saved;
        clear bytes; store_done; try clear writable; cbn [cell_upd csize Nat.eqb Nat.sub] in saved; rename saved into bytes
      end.

Section Call.
Context {rc : runConstT}.
Variables (R : footprint) (Q : machine_state -> Prop) (q fb : Z)
  (F : bvmap 5 word) (fc : bv 32).
Variables ra gp tp t0 t1 t2 va fmt handle a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word.
Local Notation ev M pc regs := (evtF image R Q (MS regs F pc fc None M (seg_rom image))).
Local Notation regs s2 s3 s4 r0 r1 r2 r3 r4 :=
  (mkR ra (wz q) gp tp t0 t1 t2 va (wz q) r0 r1 r2 r3 r4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
Local Notation desc := (wz AddrAUS.a_gzprintf_3).
Local Notation func := (wz AddrAUS.f_gzprintf).
Local Notation sh := (ShadowA.shadow_of fb).

Lemma granted (m : word -> option byte) :
  0 < fb < 2^47 -> rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  ev m (at_pc 0xb0) (regs (wz fb) (wz ShadowA.SHB) (wz fb) handle fmt a2 a3 a4) ->
  ev m (at_pc 0x70) (regs fmt (wz ShadowA.SHB) handle (wz fb) a1 a2 a3 a4).
Proof. intros bounds img next. do 5 zstep. brF_t jump. exact next. Qed.

Lemma record (m : word -> option byte) slot :
  0 <= q -> q+32 < 2^47 -> q mod 8 = 0 -> 0 < fb < 2^47 ->
  mem_inv image m -> rw_cells image m (q+24) [CB 8 slot] ->
  rng R (q+24) 8 -> rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  (forall m', munch [(q+24,q+32)] m m' -> wmono image m m' -> mem_inv image m' ->
      rw_cells image m' (q+24) [C8 (wz fb)] ->
      ev m' (at_pc 0xd4) (regs (wz fb) (wz sh) (wz fb) handle fmt (wz 0x41b58ab3) desc func)) ->
  ev m (at_pc 0xb0) (regs (wz fb) (wz ShadowA.SHB) (wz fb) handle fmt a2 a3 a4).
Proof.
  intros lower upper align bounds MI slot_bytes rs img next.
  pose proof (munch_refl [(q+24,q+32)] m) as MU. pose proof (wmono_refl image m) as WM.
  do 9 zstep. change (Z.shiftr fb 3 + ShadowA.SHB) with sh.
  eapply next; eassumption.
Qed.

Lemma header (m : word -> option byte) w0 w1 w2 :
  0<=fb -> fb + 64 <= 2^47 -> fb mod 8 = 0 -> mem_inv image m ->
  rw_cells image m fb [C8 w0;C8 w1;C8 w2] -> rng R fb 24 ->
  rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  (forall m', munch [(fb,fb+24)] m m' -> wmono image m m' -> mem_inv image m' ->
    rw_cells image m' fb [C8 (wz 0x41b58ab3);C8 desc;C8 func] ->
    ev m' (at_pc 0xe4) (regs (wz fb) (wz sh) (wz fb) handle fmt (wz (-13)) desc func)) ->
  ev m (at_pc 0xd4) (regs (wz fb) (wz sh) (wz fb) handle fmt (wz 0x41b58ab3) desc func).
Proof.
  intros low high align MI bytes rf img next.
  pose proof (munch_refl [(fb,fb+24)] m) as MU. pose proof (wmono_refl image m) as WM.
  do 4 zstep. eapply next; eassumption.
Qed.

Lemma local_shadow (m : word -> option byte) (b0 b1 b2 b3 b4 b5 b6 b7 : byte) :
  0 <= sh -> sh+8 < 2^47 -> mem_inv image m ->
  rw_cells image m sh [C1 b0; C1 b1; C1 b2; C1 b3; C1 b4; C1 b5; C1 b6; C1 b7] ->
  rng R sh 8 -> rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  (forall m', munch [(sh,sh+8)] m m' -> wmono image m m' -> mem_inv image m' ->
    rw_cells image m' sh (map (fun z => C1 (Z_to_bv 8 z)) [241;241;241;241;0;243;243;243]) ->
    ev m' (at_pc 0x108) (regs (wz fb) (wz sh) (wz fb) handle fmt (wz (-15)) desc func)) ->
  ev m (at_pc 0xe4) (regs (wz fb) (wz sh) (wz fb) handle fmt (wz (-13)) desc func).
Proof.
  intros low high MI bytes rf img next.
  set (shadow := sh) in *. pose proof (munch_refl [(shadow,shadow+8)] m) as MU. pose proof (wmono_refl image m) as WM.
  zstep.
  write_shadow_byte bytes shadow (-13) 5%nat; write_shadow_byte bytes shadow (-13) 6%nat; write_shadow_byte bytes shadow (-13) 7%nat;
  zstep; write_shadow_byte bytes shadow (-15) 0%nat; write_shadow_byte bytes shadow (-15) 1%nat; write_shadow_byte bytes shadow (-15) 2%nat; write_shadow_byte bytes shadow (-15) 3%nat.
  replace (Z_to_bv 8 (bv_unsigned (wz (-13)))) with (Z_to_bv 8 243) in bytes by (apply bv_eq;reflexivity).
  replace (Z_to_bv 8 (bv_unsigned (wz (-15)))) with (Z_to_bv 8 241) in bytes by (apply bv_eq;reflexivity).
  eapply next; eassumption.
Qed.

Lemma call_nested (m : word -> option byte) slot :
  0 <= fb -> fb+64 <= 2^47 -> fb mod 8 = 0 -> mem_inv image m ->
  rw_cells image m (fb+32) [CB 8 slot] -> rng R (fb+32) 8 ->
  rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  (forall m', munch [(fb+32,fb+40)] m m' -> wmono image m m' -> mem_inv image m' ->
    rw_cells image m' (fb+32) [C8 va] ->
    ev m' (wz AddrAUS.f_gzvprintf) (mkR (at_pc 0x114) (wz q) gp tp t0 t1 t2 va (wz q) handle fmt va desc func
      a5 a6 a7 (wz fb) (wz sh) (wz fb) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)) ->
  ev m (at_pc 0x108) (regs (wz fb) (wz sh) (wz fb) handle fmt (wz (-15)) desc func).
Proof.
  intros low high align MI bytes rf img next.
  pose proof (munch_refl [(fb+32,fb+40)] m) as MU. pose proof (wmono_refl image m) as WM.
  do 3 zstep. eapply next; eassumption.
Qed.
Definition call_writes := [(q+24,q+32); (fb,fb+24); (sh,sh+8); (fb+32,fb+40)].

Lemma to_gzvprintf (m : word -> option byte) :
  0 <= q -> q+32 < 2^47 -> q mod 8 = 0 -> 0 < fb -> fb+64 <= 2^47 -> fb mod 8 = 0 ->
  0 <= sh -> sh+8 < 2^47 -> fb+64 <= q -> sh+8 <= q -> (sh+8 <= fb \/ fb+64 <= sh) ->
  mem_inv image m -> stk image m (q+24) (q+32) -> stk image m fb (fb+64) -> stk image m sh (sh+8) ->
  rng R (q+24) 8 -> rng R fb 64 -> rng R sh 8 -> rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  (forall m', munch call_writes m m' -> wmono image m m' -> mem_inv image m' ->
    rw_cells image m' (q+24) [C8 (wz fb)] ->
    rw_cells image m' fb [C8 (wz 0x41b58ab3); C8 desc; C8 func] ->
    rw_cells image m' sh (map (fun z => C1 (Z_to_bv 8 z)) [241;241;241;241;0;243;243;243]) ->
    rw_cells image m' (fb+32) [C8 va] ->
    ev m' (wz AddrAUS.f_gzvprintf) (mkR (at_pc 0x114) (wz q) gp tp t0 t1 t2 va (wz q) handle fmt va desc func
      a5 a6 a7 (wz fb) (wz sh) (wz fb) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)) ->
  ev m (at_pc 0x70) (regs fmt (wz ShadowA.SHB) handle (wz fb) a1 a2 a3 a4).
Proof.
  intros qlo qhi qa flo fhi fa slo shi fq sq sf mi real fake shadow rr rf rs ri next.
  eapply granted; [lia|exact ri|].
  destruct (GzipStackCells.range_bytes image m _ _ (q+24) 8 real ltac:(lia) ltac:(lia)) as [slot initial].
  eapply record; try solve [eassumption|lia].
  intros m1 mu1 wm1 mi1 recorded.
  destruct (GzipStackCells.range_header image m _ _ fb fake ltac:(lia) ltac:(lia)) as (w0 & w1 & w2 & hdr).
  assert (hdr1 : rw_cells image m1 fb [C8 w0;C8 w1;C8 w2]).
  { eapply rw_cells_transport; [exact hdr|exact mu1|exact wm1|cbn [disjoint_from fst snd cells_size csize];lia]. }
  eapply header; try solve [eassumption|lia|eapply rng_sub; [exact rf|lia|lia]].
  intros m2 mu2 wm2 mi2 marked.
  destruct (GzipStackCells.shadow_bytes image m _ _ sh shadow ltac:(lia) ltac:(lia))
    as (b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & initial_shadow).
  assert (shadow2 : rw_cells image m2 sh [C1 b0; C1 b1; C1 b2; C1 b3; C1 b4; C1 b5; C1 b6; C1 b7]).
  { eapply rw_cells_transport; [|exact mu2|exact wm2|cbn [disjoint_from fst snd cells_size csize];lia].
    eapply rw_cells_transport; [exact initial_shadow|exact mu1|exact wm1|cbn [disjoint_from fst snd cells_size csize];lia]. }
  eapply local_shadow; try eassumption.
  intros m3 mu3 wm3 mi3 live.
  destruct (GzipStackCells.range_bytes image m _ _ (fb+32) 8 fake ltac:(lia) ltac:(lia)) as [unused local_slot].
  assert (slot3 : rw_cells image m3 (fb+32) [CB 8 unused]).
  { eapply rw_cells_transport; [|exact mu3|exact wm3|cbn [disjoint_from fst snd cells_size csize];lia].
    eapply rw_cells_transport; [|exact mu2|exact wm2|cbn [disjoint_from fst snd cells_size csize];lia].
    eapply rw_cells_transport; [exact local_slot|exact mu1|exact wm1|cbn [disjoint_from fst snd cells_size csize];lia]. }
  eapply call_nested; try solve [eassumption|lia|eapply rng_sub; [exact rf|lia|lia]].
  intros m4 mu4 wm4 mi4 args.
  eapply next; try eassumption.
  - intros a apart. unfold call_writes in apart. cbn [outside fst snd] in apart.
    rewrite mu4, mu3, mu2, mu1; cbn [outside fst snd]; tauto.
  - exact (wmono_trans image _ _ _ (wmono_trans image _ _ _ (wmono_trans image _ _ _ wm1 wm2) wm3) wm4).
  - eapply rw_cells_transport; [|exact mu4|exact wm4|cbn [disjoint_from fst snd cells_size csize];lia].
    eapply rw_cells_transport; [|exact mu3|exact wm3|cbn [disjoint_from fst snd cells_size csize];lia].
    eapply rw_cells_transport; [exact recorded|exact mu2|exact wm2|cbn [disjoint_from fst snd cells_size csize];lia].
  - eapply rw_cells_transport; [|exact mu4|exact wm4|cbn [disjoint_from fst snd cells_size csize];lia].
    eapply rw_cells_transport; [exact marked|exact mu3|exact wm3|cbn [disjoint_from fst snd cells_size csize];lia].
  - eapply rw_cells_transport; [exact live|exact mu4|exact wm4|cbn [disjoint_from fst snd cells_size csize map];lia].
Qed.
End Call.
