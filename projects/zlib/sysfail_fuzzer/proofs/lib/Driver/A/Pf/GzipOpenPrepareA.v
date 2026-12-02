(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Walk Arr Frame Mem ZBridge RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzOpenWalkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipOpenSelectA GzipOpenResetA GzipModeStartA.
Import ListNotations.
Local Open Scope Z_scope.
Module U := GzOpenWalkU.
Module Select := GzipOpenSelectA.
Module Reset := GzipOpenResetA.
Module Start := GzipModeStartA.
#[local] Abbreviation wz := (Z_to_bv 64).
Definition is_read s := match s with Select.reading=>true | _=>false end.
Definition offset s r := match s with Select.reading=>if r=?-1 then 0 else r | _=>0 end.
Definition first s (p r : Z) := match s with Select.writing=>p | _=>r end.

Ltac at_base zero :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
    let B:=fresh "byte" in let A:=fresh "access" in
    destruct (zero mx 0 ltac:(eassumption) ltac:(lia)) as [B A];
    rewrite Z.add_0_r in B,A;unfold shadow_of in B,A;zstep;clear B A
  end.
Section Prepare.
Context {rc : runConstT} (R : footprint) (Q : machine_state -> Prop).
Lemma fields m q gp tp p fd (path : word) dest n gm s J l0 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    link save0 save1 save9 save10 r t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc :
  0<p -> p+248<=q -> q+176<=2^47 -> (r=(-1) \/ 0<=r<2^63) -> gm_mode gm=Select.mode s ->
  gz_blkA m p -> gz_fpA R p -> rng R q 176 -> mem_inv psegsAS m ->
  rw_cells psegsAS m p (U.ocells gm fd dest J) ->
  rw_cells psegsAS m q (Start.loopframe p l0 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
  (forall mx x0 x2 x3 x5 x7 x9 x10 x11 a4', rw_cells psegsAS mx p (Reset.cells (is_read s) false gm fd dest (offset s r) J) ->
    munch [(p,p+248)] m mx -> wmono psegsAS m mx -> mem_inv psegsAS mx ->
    evtF psegsAS R Q (MS (Reset.regs (is_read s) link q gp tp p x0 x2 x3 x5 x7 x9 x10 x11 t0 t1 t2 a4' a5 a6 a7 t3 t4 t5 t6)
      F (wz (AddrAS.f_gz_open+1832)) fc None mx (seg_rom psegsAS))) ->
  evtF psegsAS R Q (MS (Select.working s link q gp tp p fd n path save0 save1 save9 save10 t0 t1 t2 (wz (first s p r))
    a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz (Select.site s)) fc None m (seg_rom psegsAS)).
Proof.
  intros pos upper top range md block fp stack inv state frame next.
  pose proof (Reset.shadow m R p pos ltac:(lia) block fp) as zero. pose proof (proj1 fp) as alloc.
  pose proof (munch_refl [(p,p+248)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  unfold U.ocells in state. rewrite md in state. unfold Start.loopframe in frame.
  unfold Select.working,Select.site,Reset.regs,Reset.cells,shadow_of in *.
  destruct s;cbn [first offset is_read Select.mode andb negb] in state,next |- *.
  Local Ltac walk zero :=
    repeat lazymatch goal with |- evtF _ _ _ (MS _ _ (wz ?pc) _ _ _ _) =>
      let k:=eval vm_compute in (pc-AddrAS.f_gz_open) in
      lazymatch k with
      | 1832 => fail
      | 0x5a0 => Reset.at_shadow zero 80
      | 0x5bc => Reset.at_shadow zero 24
      | 0x5d0 => at_base zero
      | 0x5ec => Reset.at_shadow zero 92
      | 0x0610 => Reset.at_shadow zero 88
      | 0x069c => Reset.at_shadow zero 24
      | 0x06bc => at_base zero
      | 0x06d4 => Reset.at_shadow zero 92
      | 0x06f8 => at_base zero
      | 0x0710 => Reset.at_shadow zero 92
      | _ => zstep;try lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?b then _ else _) _ _ _ _) =>
          let v:=eval vm_compute in b in replace b with v by (vm_compute;reflexivity);cbv iota end
      end end.
  all: walk zero.
  1: pose proof (U.start_word r range) as start;
    assert (mask : Z.land (r+1) 18446744073709551615=r+1) by
      (change 18446744073709551615 with (Z.ones 64);rewrite Z.land_ones by lia;apply Z.mod_small;lia);
    rewrite mask in start;first [rewrite start in state|rewrite (U.start_word r range) in state].
  all: eapply next;eassumption.
Qed.
End Prepare.
