(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA DASImg RTlsA ExitKitSA LocPin0InstSA GzCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface AInstanceFSA ABase AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require EkitPresAS AciRowsSA.
Local Open Scope Z_scope.
Local Notation AI:=AInstanceFSA.AI_SA.

Lemma locale_after {rc:runConstT} F W m m' : ArmStmtSA.presFA AI F W m m' -> LocPin0InstSA.exit_kitSA0 m ->
  GzLocaleP.LOCALE_OK DASImg.psegsAS m' (Z_to_bv 64 ABase.ATP).
Proof.
  intros P [(_ & _ & L) _]. eapply (ExitKitSA.LOCALE_OK_magreeSA ExitKitSA.locale_tlsSA m m');[|auto|exact L].
  eapply EkitPresAS.presFA_magreeSA;[exact P|]. intros a R.
  split.
  - assert (C:exists iv, In iv (AMalloc_iface.aci AI) /\ fst iv<=RTlsA.RATP_A-48 /\ RTlsA.RATP_A-40<=snd iv).
    { rewrite AInstanceFSA.AI_SA_aci. apply AciRowsSA.covb_ok;vm_compute;reflexivity. }
    destruct C as (iv & I & U & V). exists iv. split;[exact I|unfold ExitKitSA.locale_tlsSA in R;lia].
  - apply LocPin0InstSA.locale_fp_alibSA. left. exact R.
Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LocPin0SA.
Lemma pin0_after {rc:runConstT} F W m m' : ArmStmtSA.presFA AI F W m m' -> LocPin0InstSA.exit_kitSA0 m ->
  LocPin0SA.gz_locale_pin0A DASImg.psegsAS AciLocaleSA.LOCP_SA m' (Z_to_bv 64 ABase.ATP).
Proof.
  intros P [_ PIN].
  refine (LocPin0SA.gz_locale_pin0A_magree _ _ _ (GzCallA.gz_locale_fpA AciLocaleSA.LOCP_SA (Z_to_bv 64 RTlsA.RATP_A)) m m' _ (fun a H=>H) PIN).
  eapply EkitPresAS.presFA_magreeSA;[exact P|]. intros a R. split;[|exact (LocPin0InstSA.locale_fp_alibSA a R)].
  unfold GzCallA.gz_locale_fpA in R. change (bv_unsigned (Z_to_bv 64 RTlsA.RATP_A)) with RTlsA.RATP_A in R.
  destruct R as [R|R].
  all: let L:=fresh in let H:=fresh in let iv:=fresh in let I:=fresh in
       match type of R with ?lo <= _ < ?hi =>
         assert (C:exists iv, In iv (AMalloc_iface.aci AI) /\ fst iv<=lo /\ hi<=snd iv) by
           (rewrite AInstanceFSA.AI_SA_aci;apply AciRowsSA.covb_ok;vm_compute;reflexivity);
         destruct C as (iv & I & L & H);exists iv;split;[exact I|lia]
       end.
Qed.

Lemma pin_after {rc:runConstT} F W m m' : ArmStmtSA.presFA AI F W m m' -> LocPin0InstSA.exit_kitSA0 m ->
  GzCallA.gz_locale_pinA DASImg.psegsAS AciLocaleSA.LOCP_SA m' (Z_to_bv 64 ABase.ATP).
Proof. intros kept kit. exact (proj1 (pin0_after F W m m' kept kit)). Qed.
