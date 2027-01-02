(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU DAUSImg RTlsA ExitKitSAU LocPin0InstSAU GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU ABase AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require EkitPresAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GlobalShadowAU.
Local Open Scope Z_scope.
Local Notation AI:=AInstanceFSAU.AI_SA.

Lemma locale_after {rc:runConstT} F W m m' : ArmStmtSAU.presFA AI F W m m' -> LocPin0InstSAU.exit_kitSAU0 m ->
  GzLocaleP.LOCALE_OK DAUSImg.psegsAUS m' (Z_to_bv 64 ABase.ATP).
Proof.
  intros P [(_ & _ & L) _]. eapply (ExitKitSAU.LOCALE_OK_magreeSAU ExitKitSAU.locale_tlsSAU m m');[|auto|exact L].
  eapply EkitPresAS.presFA_magreeSAU;[exact P|]. intros a R.
  split.
  - assert (C:exists iv, In iv (AMalloc_iface.aci AI) /\ fst iv<=RTlsA.RATP_A-48 /\ RTlsA.RATP_A-40<=snd iv).
    { rewrite AInstanceFSAU.AI_SA_aci. apply GlobalShadowAU.covb_ok;vm_compute;reflexivity. }
    destruct C as (iv & I & U & V). exists iv. split;[exact I|unfold ExitKitSAU.locale_tlsSAU in R;lia].
  - apply LocPin0InstSAU.locale_fp_alibSAU. left. exact R.
Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LocPin0SAU.
Lemma pin0_after {rc:runConstT} F W m m' : ArmStmtSAU.presFA AI F W m m' -> LocPin0InstSAU.exit_kitSAU0 m ->
  LocPin0SAU.gz_locale_pin0A DAUSImg.psegsAUS AciLocaleSAU.LOCP_SAU m' (Z_to_bv 64 ABase.ATP).
Proof.
  intros P [_ PIN].
  refine (LocPin0SAU.gz_locale_pin0A_magree _ _ _ (GzCallAU.gz_locale_fpA AciLocaleSAU.LOCP_SAU (Z_to_bv 64 RTlsA.RATP_A)) m m' _ (fun a H=>H) PIN).
  eapply EkitPresAS.presFA_magreeSAU;[exact P|]. intros a R. split;[|exact (LocPin0InstSAU.locale_fp_alibSAU a R)].
  unfold GzCallAU.gz_locale_fpA in R. change (bv_unsigned (Z_to_bv 64 RTlsA.RATP_A)) with RTlsA.RATP_A in R.
  destruct R as [R|R].
  all: let L:=fresh in let H:=fresh in let iv:=fresh in let I:=fresh in
       match type of R with ?lo <= _ < ?hi =>
         assert (C:exists iv, In iv (AMalloc_iface.aci AI) /\ fst iv<=lo /\ hi<=snd iv) by
           (rewrite AInstanceFSAU.AI_SA_aci;apply GlobalShadowAU.covb_ok;vm_compute;reflexivity);
         destruct C as (iv & I & L & H);exists iv;split;[exact I|lia]
       end.
Qed.

Lemma pin_after {rc:runConstT} F W m m' : ArmStmtSAU.presFA AI F W m m' -> LocPin0InstSAU.exit_kitSAU0 m ->
  GzCallAU.gz_locale_pinA DAUSImg.psegsAUS AciLocaleSAU.LOCP_SAU m' (Z_to_bv 64 ABase.ATP).
Proof. intros kept kit. exact (proj1 (pin0_after F W m m' kept kit)). Qed.
