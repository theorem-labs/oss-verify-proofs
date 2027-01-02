(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS GzReadM GzReadFuel GzGetsM SysReach GzReadKeepS GzReadCP0.
Import ListNotations.
Open Scope Z_scope.

Section GetsKeep.
  Variable strerr : Z -> list Z.
  Variable gzerr : forall {G : Type}, ZHooksS.gzhooks G -> gzst -> Z -> option (list Z) -> ZIface.SM G gzst.
  Variable look : forall {G : Type}, ZHooksS.gzhooks G -> gzst -> ZIface.SM G (Z * gzst).
  Variable decomp : forall {G : Type}, ZHooksS.gzhooks G -> gzst -> GzReadM.gz_target -> Z -> ZIface.SM G (Z * list Z * gzst).
  Hypothesis ER : forall g e msg, SysReach.gz_runkeep (gz_mode g) (fun g' => g') (fun hk => gzerr hk g e msg).
  Hypothesis LK : forall g, SysReach.gz_runkeep (gz_mode g) snd (fun hk => look hk g).
  Hypothesis DC : forall g tgt n, SysReach.gz_runkeep (gz_mode g) snd (fun hk => decomp hk g tgt n).

  Lemma gzgets_loop_runkeep : forall fuel ffuel left acc g,
    SysReach.gz_runkeep (gz_mode g) snd
      (fun hk => GzGetsM.gzgets_loop strerr (@gzerr) (@look) (@decomp) hk fuel ffuel left acc g).
  Proof using ER LK DC.
    induction fuel as [|f IH]; intros ffuel left acc g garb gh a gh' H; cbn [GzGetsM.gzgets_loop] in H.
    { apply GzReadCP0.sret_mret in H as (-> & ->). split; [apply SysReach.sr_refl | reflexivity]. }
    apply GzReadCP0.sbind_mret in H as ([r g1] & gh1 & E1 & H).
    assert (K1 : SysReach.SysReach (ZHooksS.gs_sys gh) (ZHooksS.gs_sys gh1) /\ gz_mode g1 = gz_mode g).
    { destruct (gz_have g =? 0).
      - exact (GzReadKeepS.gz_fetch_m_runkeep strerr (@gzerr) (@look) (@decomp) ER LK DC ffuel g garb gh (r, g1) gh1 E1).
      - apply GzReadCP0.sret_mret in E1 as (E & ->). injection E as _ ->. split; [apply SysReach.sr_refl | reflexivity]. }
    destruct K1 as [R1 M1].
    cbv beta iota zeta in H.
    match type of H with context [GzGetsM.eol_index ?l ?i] => destruct (GzGetsM.eol_index l i) end;
      cbv beta iota in H;
      repeat match type of H with context [if ?c then _ else _] => destruct c end;
      first
        [ apply GzReadCP0.sret_mret in H as (-> & ->); split; [exact R1 | exact M1]
        | destruct (IH _ _ _ _ garb gh1 a gh' H) as [R2 M2];
          split; [exact (SysReach.sysreach_trans _ _ _ R1 R2) | rewrite M2; exact M1] ].
  Qed.

  Lemma gzgets_m_runkeep : forall sfuel ffuel len g,
    SysReach.gz_runkeep (gz_mode g) snd
      (fun hk => GzGetsM.gzgets_m strerr (@gzerr) (@look) (@decomp) hk sfuel ffuel len g).
  Proof using ER LK DC.
    intros sfuel ffuel len g garb gh a gh' H. unfold GzGetsM.gzgets_m in H.
    destruct (len <? 1); [apply GzReadCP0.sret_mret in H as (-> & ->); split; [apply SysReach.sr_refl | reflexivity]|].
    destruct (negb (gz_mode g =? GZ_READ));
      [apply GzReadCP0.sret_mret in H as (-> & ->); split; [apply SysReach.sr_refl | reflexivity]|].
    match type of H with (if ?c then _ else _) _ = _ => destruct c end;
      [apply GzReadCP0.sret_mret in H as (-> & ->); split; [apply SysReach.sr_refl | reflexivity]|].
    apply GzReadCP0.sbind_mret in H as (g1 & gh1 & E1 & H).
    assert (K1 : SysReach.SysReach (ZHooksS.gs_sys gh) (ZHooksS.gs_sys gh1) /\ gz_mode g1 = gz_mode g).
    { destruct (negb (gz_again g =? 0)).
      - exact (ER g ZIface.Z_OK None garb gh g1 gh1 E1).
      - apply GzReadCP0.sret_mret in E1 as (-> & ->). split; [apply SysReach.sr_refl | reflexivity]. }
    destruct K1 as [R1 M1]. cbv beta in H.
    apply GzReadCP0.sbind_mret in H as ([rs g2] & gh2 & E2 & H).
    assert (K2 : SysReach.SysReach (ZHooksS.gs_sys gh1) (ZHooksS.gs_sys gh2) /\ gz_mode g2 = gz_mode g1).
    { destruct (negb (gz_skip g1 =? 0)).
      - exact (GzReadKeepS.gz_skip_m_runkeep strerr (@gzerr) (@look) (@decomp) ER LK DC sfuel ffuel g1 garb gh1 (rs, g2) gh2 E2).
      - apply GzReadCP0.sret_mret in E2 as (E & ->). injection E as _ ->. split; [apply SysReach.sr_refl | reflexivity]. }
    destruct K2 as [R2 M2]. pose proof (SysReach.sysreach_trans _ _ _ R1 R2) as R12.
    cbv beta iota zeta in H.
    destruct (rs =? -1); [apply GzReadCP0.sret_mret in H as (-> & ->); split; [exact R12 | cbn; rewrite M2; exact M1]|].
    apply GzReadCP0.sbind_mret in H as ([bytes g3] & gh3 & E3 & H).
    assert (K3 : SysReach.SysReach (ZHooksS.gs_sys gh2) (ZHooksS.gs_sys gh3) /\ gz_mode g3 = gz_mode g2).
    { destruct (len - 1 =? 0).
      - apply GzReadCP0.sret_mret in E3 as (E & ->). injection E as _ ->. split; [apply SysReach.sr_refl | reflexivity].
      - exact (gzgets_loop_runkeep _ ffuel _ [] g2 garb gh2 (bytes, g3) gh3 E3). }
    destruct K3 as [R3 M3]. pose proof (SysReach.sysreach_trans _ _ _ R12 R3) as R123.
    cbv beta iota in H.
    match type of H with context [if ?c then _ else _] => destruct c end;
      (apply GzReadCP0.sret_mret in H as (-> & ->); split; [exact R123 | cbn; rewrite M3, M2; exact M1]).
  Qed.
End GetsKeep.

 
Lemma gzgets_m_runkeep_rd : forall strerr f sfuel ffuel len g,
  SysReach.gz_runkeep (gz_mode g) snd
    (fun hk => GzGetsM.gzgets_m strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f)
                 hk sfuel ffuel len g).
Proof.
  intros strerr f. exact (gzgets_m_runkeep strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr)
                            (@GzReadFuel.rd_decomp strerr f) SysReach.gz_runkeep_gz_error_h
                            (GzReadKeepS.rd_look_runkeep strerr) (GzReadKeepS.rd_decomp_runkeep strerr f)).
Qed.
