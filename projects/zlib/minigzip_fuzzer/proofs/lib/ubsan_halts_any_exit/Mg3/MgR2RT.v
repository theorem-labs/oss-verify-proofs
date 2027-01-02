(** * Mg3.MgR2RT — R2RT, pc-inflate's half of R2L (pc-inflate, 2026-11-03; minigzip's plain halts row)

    [r2rt] is MgS3J's [R2RT] body word for word, over MgRInv's [r2_fit] with        's room premise
    [Forall (fun o => iop_ao o <= 2 ^ 31) ops] (MgRInv 20b0ff6a; with |x| <= 2^20 it gives Z1's |x| + room < 2^32).
    So [R2RT] is [r2rt] by [exact]. MgHarness is not imported (it needs the problem's SrcO_ image), so MG_MAXSIZE is
    written as its value 1048576; [exact] sees through it.
    - The read side's session is ZRun's at [ptr := gptr]: [i_step] is [zi_step] (the same text), [i_run ops] is
      [zi_run (map zop_of ops)], [i_fed] is [zi_fed], [i0_of q j] is [i0 j q].
    - fmagic and B3 come from the premise's first four bytes (R2/ZR2: head4, z_dec); r2_fit is Z1 (R2/ZR2.z_r2fit);
      istep_fit and istep_prog are R2/ZD3.z_istep. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms Inflate HarnessFacts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import IRealS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzModelsRS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgIStep MgISess MgRInv.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Base Chunk Inflate Codec.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require ZRepro.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.R2 Require ZRun ZB3Top ZD3 ZR2.
Import ListNotations.
Open Scope Z_scope.

Module RB := OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel.Base.
Module RC := OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel.Chunk.
Module RI := OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel.Inflate.
Module RCo := OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel.Codec.

(** the read side's session is ZRun's at gptr *)
Definition zop_of (o : iop) : @ZRun.ziop gptr := ZRun.mkZIOp (iop_extra o) (iop_ao o) (iop_alloc o).

Lemma i_step_z : forall i inb ao a, i_step i inb ao a = ZRun.zi_step i inb ao a.
Proof. reflexivity. Qed.

Lemma i_run_z : forall ops i u, i_run i u ops = ZRun.zi_run i u (map zop_of ops).
Proof.
  induction ops as [|o ops IH]; intros i u; [reflexivity|].
  cbn [i_run ZRun.zi_run map zop_of ZRun.zop_extra ZRun.zop_ao ZRun.zop_alloc]. rewrite i_step_z.
  destruct (ZRun.zi_step i (u ++ iop_extra o) (iop_ao o) (iop_alloc o)) as [[[[i1 used] outb] rc] m].
  cbv beta iota. rewrite IH. reflexivity.
Qed.

Lemma i_fed_z : forall ops, i_fed ops = ZRun.zi_fed (map zop_of ops).
Proof. intros ops. unfold i_fed, ZRun.zi_fed. rewrite map_map. reflexivity. Qed.

Lemma i0_of_eq : forall q j, i0_of q j = ZRun.i0 j q.
Proof. intros q j. unfold i0_of, ZRun.i0. destruct (init31 j) as [s z]. reflexivity. Qed.

Check 9001%nat.

(** MgS3J's R2RT body *)
Theorem r2rt : forall (F x : list Z) z s s' z',
  RI.inflateInit2 RCo.z_fresh RCo.state_fresh 31 = Some (z, s) ->
  ZRepro.zr_inf_call RB.Z_NO_FLUSH s z F (RC.zlen x) = Some (RB.Z_STREAM_END, RC.zlen F, s', z', x) ->
  firstn 4 F = [31; 139; 8; 0] -> zlen x <= 1048576 (* MgHarness.MG_MAXSIZE *) -> zlen F <= 4294967290 ->
  Forall (fun b => 0 <= b < 256) F ->
  fmagic F /\ (F <> [] -> r2_fit F x) /\ (F <> [] -> istep_fit F) /\ (F <> [] -> istep_prog F).
Proof.
  intros F x z s s' z' Hi E H4 Hx HF Hb.
  rewrite ZB3Top.rt_init31_eq in Hi. injection Hi as <- <-.
  rewrite !ZB3Top.zlen_zlength in E.
  assert (Hx' : zlength x < 2 ^ 31) by (unfold zlength; cbv [zlen] in Hx; lia).
  assert (HF' : zlength F < 2 ^ 32) by (unfold zlength; cbv [zlen] in HF; lia).
  pose proof (ZR2.z_dec F x s' z' E H4 Hx' HF' Hb) as D.
  destruct (ZR2.head4 F H4) as (H2 & H0 & H1 & H2b & H3b).
  (* zlib 1.4 (s2, 2026-11-12): fmagic gives the FOUR header bytes gz_look tests (31 139 8, flags below 32) *)
  pose proof (f_equal (@length Z) H4) as HL4. rewrite length_firstn in HL4. cbn [length] in HL4.
  split; [| split; [| split]].
  - intros _. split; [unfold zlen; lia|]. split; [exact H0|]. split; [exact H1|]. split; [exact H2b|].
    replace (lget F 3) with 0 by (symmetry; exact H3b). lia.
  - intros _ q j ops i u codes outs Er Hpre Hao Hx2 _.
    rewrite i0_of_eq, i_run_z in Er.
    assert (Pre : exists rest, F = ZRun.zi_fed (map zop_of ops) ++ rest).
    { destruct Hpre as (rest & Hr). exists rest. rewrite <- i_fed_z. exact Hr. }
    assert (Ao : Forall (fun o => 0 < ZRun.zop_ao o < 2 ^ 32) (map zop_of ops)) by (apply Forall_map; exact Hao).
    assert (Ax : Forall (fun o => zlength x + ZRun.zop_ao o < 2 ^ 32) (map zop_of ops)).
    { apply Forall_map. eapply Forall_impl; [| exact Hx2]. intros o Ho. cbv beta in *.
      unfold zop_of. cbn [ZRun.zop_ao]. lia. }
    destruct (ZR2.z_r2fit gptr F x j q (map zop_of ops) i u codes outs (D gptr j q) Hb HF' Er Pre Ao Ax)
      as (A & B & C).
    split; [exact A | split; [exact B|]].
    intros L. destruct (C L) as (U & Fd). split; [exact U | rewrite i_fed_z; exact Fd].
  - intros _ q j ops i u codes outs o i' used outb rc msg Er _ Hao Hok S.
    rewrite i0_of_eq, i_run_z in Er. rewrite i_step_z in S.
    assert (Ho : 0 < iop_ao o).
    { apply Forall_app in Hao. destruct Hao as (_ & Ho). inversion Ho as [|? ? Ho1 _]. lia. }
    destruct (ZD3.z_istep j q (map zop_of ops) i u codes outs (zop_of o) i' used outb rc msg Er Ho Hok S)
      as (Bd & _).
    exact Bd.
  - intros _ q j ops i u codes outs o i' used outb rc msg Er _ Hao Hok S.
    rewrite i0_of_eq, i_run_z in Er. rewrite i_step_z in S.
    assert (Ho : 0 < iop_ao o).
    { apply Forall_app in Hao. destruct Hao as (_ & Ho). inversion Ho as [|? ? Ho1 _]. lia. }
    destruct (ZD3.z_istep j q (map zop_of ops) i u codes outs (zop_of o) i' used outb rc msg Er Ho Hok S)
      as (_ & Pg).
    exact Pg.
Qed.

Check 9002%nat.
