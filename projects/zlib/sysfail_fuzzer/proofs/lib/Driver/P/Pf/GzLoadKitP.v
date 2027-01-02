(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS SysState SysStateBody GzReadM GzReadFacts.
Import ListNotations.
Open Scope Z_scope.

 
Fixpoint load_run (fuel : nat) (fd len : Z) (acc : list Z) (s : SysState.sysS) (e : Z)
    : Z * list Z * SysState.sysS * Z :=
  match fuel with
  | O => (0, acc, s, e)
  | S f =>
      let '(r, e', bs, s') :=
        SysState.sys_read s e fd (Z.min (len - Z.of_nat (length acc)) GzReadM.GZ_LOAD_MAX) false in
      if r <=? 0 then (r, acc, s', e')
      else if Z.of_nat (length acc) + r <? len then load_run f fd len (acc ++ bs) s' e'
      else (r, acc ++ bs, s', e')
  end.

Lemma gz_load_loop_run : forall (garb : Z -> Z -> Z) (fuel : nat) (fd len : Z) (acc : list Z) (t sc : Z) (cf : list Z)
    (s : SysState.sysS) (e : Z) (l : list ZHooksD.zev),
  GzReadM.gz_load_loop (ZHooksS.hooksS garb) fuel fd len acc (ZHooksS.mkGS t sc cf s e l)
  = let '(r, acc', s', e') := load_run fuel fd len acc s e in
    Prog.MRet ((r, acc'), ZHooksS.mkGS t sc cf s' e' l).
Proof.
  intros garb fuel. induction fuel as [|f IH]; intros fd len acc t sc cf s e l.
  - reflexivity.
  - cbn [GzReadM.gz_load_loop load_run]. cbv zeta. unfold ZIface.sbind at 1.
    cbn [ZHooksS.hooksS ZHooksS.gh_read]. unfold ZHooksS.sys_read_step.
    cbn [ZHooksS.gs_sys ZHooksS.gs_errno ZHooksS.gs_tick ZHooksS.gs_log].
    destruct (SysState.sys_read s e fd (Z.min (len - Z.of_nat (length acc)) GzReadM.GZ_LOAD_MAX) false)
      as [[[r e'] bs] s'].
    unfold ZHooksS.gs_with. cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg].
    cbn [Prog.mbind fst snd]. cbv beta iota zeta.
    destruct (r <=? 0); [reflexivity|].
    destruct (Z.of_nat (length acc) + r <? len); [apply IH| reflexivity].
Qed.

 
Section LoadRun.
  Variable strerr : Z -> list Z.
  Variable err : forall G : Type, ZHooksS.gzhooks G -> gzst -> Z -> option (list Z) -> ZIface.SM G gzst.
  Variable garb : Z -> Z -> Z.
  #[local] Abbreviation HK := (ZHooksS.hooksS garb).
  #[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).

  Lemma glk_set_errno : forall (A : Type) (v : Z) (k : unit -> SMG A) t sc cf s e l,
    ZIface.sbind (ZHooksS.gh_set_errno HK v) k (ZHooksS.mkGS t sc cf s e l) = k tt (ZHooksS.mkGS t sc cf s v l).
  Proof using Type. reflexivity. Qed.
  Lemma glk_errno : forall (A : Type) (k : Z -> SMG A) t sc cf s e l,
    ZIface.sbind (ZHooksS.gh_errno HK) k (ZHooksS.mkGS t sc cf s e l) = k e (ZHooksS.mkGS t sc cf s e l).
  Proof using Type. reflexivity. Qed.
  Lemma glk_loop : forall (A : Type) (fuel : nat) (fd len : Z) (acc : list Z) (k : Z * list Z -> SMG A) t sc cf s e l
      r acc' s' e',
    load_run fuel fd len acc s e = (r, acc', s', e') ->
    ZIface.sbind (GzReadM.gz_load_loop HK fuel fd len acc) k (ZHooksS.mkGS t sc cf s e l)
    = k (r, acc') (ZHooksS.mkGS t sc cf s' e' l).
  Proof using Type.
    intros A fuel fd len acc k t sc cf s e l r acc' s' e' H. unfold ZIface.sbind.
    rewrite gz_load_loop_run. rewrite H. reflexivity.
  Qed.

   
  Lemma glk_head : forall (g : gzst) (len : Z) t sc cf s e l r bytes s1 e1,
    load_run (S (Z.to_nat len)) (gz_fd g) len [] s 0 = (r, bytes, s1, e1) ->
    GzReadM.gz_load_m strerr err HK g len (ZHooksS.mkGS t sc cf s e l)
    = (if r <? 0 then
         ZIface.sbind (ZHooksS.gh_errno HK)
           (fun e0 =>
              if e0 =? SysState.EAGAIN then
                if negb (length bytes =? 0)%nat then ZIface.sret (0, bytes, gz_set_again 1 (gz_set_again 0 g))
                else ZIface.sbind (err _ HK (gz_set_again 1 (gz_set_again 0 g)) ZIface.Z_ERRNO (Some (strerr e0)))
                       (fun g2 => ZIface.sret (-1, bytes, g2))
              else ZIface.sbind (err _ HK (gz_set_again 0 g) ZIface.Z_ERRNO (Some (strerr e0)))
                     (fun g2 => ZIface.sret (-1, bytes, g2)))
       else if r =? 0 then ZIface.sret (0, bytes, gz_set_eof 1 (gz_set_again 0 g))
       else ZIface.sret (0, bytes, gz_set_again 0 g)) (ZHooksS.mkGS t sc cf s1 e1 l).
  Proof using Type.
    intros g len t sc cf s e l r bytes s1 e1 HR. unfold GzReadM.gz_load_m. cbv zeta.
    rewrite glk_set_errno. cbv beta. rewrite (glk_loop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HR). reflexivity.
  Qed.

   
  Lemma gz_load_m_run_ok : forall (g : gzst) (len : Z) t sc cf s e l r bytes s1 e1,
    load_run (S (Z.to_nat len)) (gz_fd g) len [] s 0 = (r, bytes, s1, e1) -> 0 < r ->
    GzReadM.gz_load_m strerr err HK g len (ZHooksS.mkGS t sc cf s e l)
    = Prog.MRet ((0, bytes, gz_set_again 0 g), ZHooksS.mkGS t sc cf s1 e1 l).
  Proof using Type.
    intros g len t sc cf s e l r bytes s1 e1 HR Hr. rewrite (glk_head g len t sc cf s e l r bytes s1 e1 HR).
    replace (r <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
    replace (r =? 0) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
  Qed.

   
  Lemma gz_load_m_run_eof : forall (g : gzst) (len : Z) t sc cf s e l r bytes s1 e1,
    load_run (S (Z.to_nat len)) (gz_fd g) len [] s 0 = (r, bytes, s1, e1) -> r = 0 ->
    GzReadM.gz_load_m strerr err HK g len (ZHooksS.mkGS t sc cf s e l)
    = Prog.MRet ((0, bytes, gz_set_eof 1 (gz_set_again 0 g)), ZHooksS.mkGS t sc cf s1 e1 l).
  Proof using Type.
    intros g len t sc cf s e l r bytes s1 e1 HR Hr. rewrite (glk_head g len t sc cf s e l r bytes s1 e1 HR).
    subst r. reflexivity.
  Qed.

   
  Lemma gz_load_m_run_again : forall (g : gzst) (len : Z) t sc cf s e l r bytes s1 e1,
    load_run (S (Z.to_nat len)) (gz_fd g) len [] s 0 = (r, bytes, s1, e1) -> r < 0 -> e1 = SysState.EAGAIN ->
    bytes <> [] ->
    GzReadM.gz_load_m strerr err HK g len (ZHooksS.mkGS t sc cf s e l)
    = Prog.MRet ((0, bytes, gz_set_again 1 (gz_set_again 0 g)), ZHooksS.mkGS t sc cf s1 e1 l).
  Proof using Type.
    intros g len t sc cf s e l r bytes s1 e1 HR Hr He Hb. rewrite (glk_head g len t sc cf s e l r bytes s1 e1 HR).
    replace (r <? 0) with true by (symmetry; apply Z.ltb_lt; lia). rewrite glk_errno. cbv beta.
    subst e1. rewrite Z.eqb_refl. destruct bytes as [|b0 bt]; [contradiction|]. reflexivity.
  Qed.

   
  Lemma gz_load_m_run_again_err : forall (g : gzst) (len : Z) t sc cf s e l r bytes s1 e1,
    load_run (S (Z.to_nat len)) (gz_fd g) len [] s 0 = (r, bytes, s1, e1) -> r < 0 -> e1 = SysState.EAGAIN ->
    bytes = [] ->
    GzReadM.gz_load_m strerr err HK g len (ZHooksS.mkGS t sc cf s e l)
    = ZIface.sbind (err _ HK (gz_set_again 1 (gz_set_again 0 g)) ZIface.Z_ERRNO (Some (strerr e1)))
        (fun g2 => ZIface.sret (-1, bytes, g2)) (ZHooksS.mkGS t sc cf s1 e1 l).
  Proof using Type.
    intros g len t sc cf s e l r bytes s1 e1 HR Hr He Hb. rewrite (glk_head g len t sc cf s e l r bytes s1 e1 HR).
    replace (r <? 0) with true by (symmetry; apply Z.ltb_lt; lia). rewrite glk_errno. cbv beta.
    subst e1 bytes. rewrite Z.eqb_refl. reflexivity.
  Qed.

   
  Lemma gz_load_m_run_err : forall (g : gzst) (len : Z) t sc cf s e l r bytes s1 e1,
    load_run (S (Z.to_nat len)) (gz_fd g) len [] s 0 = (r, bytes, s1, e1) -> r < 0 -> e1 <> SysState.EAGAIN ->
    GzReadM.gz_load_m strerr err HK g len (ZHooksS.mkGS t sc cf s e l)
    = ZIface.sbind (err _ HK (gz_set_again 0 g) ZIface.Z_ERRNO (Some (strerr e1)))
        (fun g2 => ZIface.sret (-1, bytes, g2)) (ZHooksS.mkGS t sc cf s1 e1 l).
  Proof using Type.
    intros g len t sc cf s e l r bytes s1 e1 HR Hr He. rewrite (glk_head g len t sc cf s e l r bytes s1 e1 HR).
    replace (r <? 0) with true by (symmetry; apply Z.ltb_lt; lia). rewrite glk_errno. cbv beta.
    replace (e1 =? SysState.EAGAIN) with false by (symmetry; apply Z.eqb_neq; exact He). reflexivity.
  Qed.
End LoadRun.

 
Section LoadEvt.
  Variable segs : list Segment.
  Variables fd len : Z.
   
  Variable I : list Z -> SysState.sysS -> Z -> machine_state -> Prop.
  Variable E : Z -> list Z -> SysState.sysS -> Z -> machine_state -> Prop.
   
  Hypothesis TURN : forall acc s e ms, I acc s e ms -> SysState.sys_wf s -> Z.of_nat (length acc) < len ->
    let '(r, e', bs, s') :=
      SysState.sys_read s e fd (Z.min (len - Z.of_nat (length acc)) GzReadM.GZ_LOAD_MAX) false in
    evt segs (fun ms' => if r <=? 0 then E r acc s' e' ms'
                         else if Z.of_nat (length acc) + r <? len then I (acc ++ bs) s' e' ms'
                         else E r (acc ++ bs) s' e' ms') ms.

  Lemma load_loop_evt_fuel : forall (n : nat) acc s e ms, I acc s e ms -> SysState.sys_wf s ->
    Z.of_nat (length acc) < len -> (Z.to_nat (len - Z.of_nat (length acc)) < n)%nat ->
    evt segs (fun ms' => let '(r, acc', s', e') := load_run n fd len acc s e in E r acc' s' e' ms') ms.
  Proof using TURN.
    induction n as [|n IH]; intros acc s e ms HI WF HL HF; [lia|].
    pose proof (TURN acc s e ms HI WF HL) as T. cbn [load_run].
    pose proof (GzReadFacts.sys_read_ret_len s e fd (Z.min (len - Z.of_nat (length acc)) GzReadM.GZ_LOAD_MAX) false WF)
      as RLN.
    assert (N0 : 0 <= Z.min (len - Z.of_nat (length acc)) GzReadM.GZ_LOAD_MAX)
      by (unfold GzReadM.GZ_LOAD_MAX; lia).
    pose proof (SysStateBody.sys_read_wf s e fd (Z.min (len - Z.of_nat (length acc)) GzReadM.GZ_LOAD_MAX) false WF N0)
      as WF'.
    destruct (SysState.sys_read s e fd (Z.min (len - Z.of_nat (length acc)) GzReadM.GZ_LOAD_MAX) false)
      as [[[r e'] bs] s'].
    cbn [snd] in WF'. cbv beta iota zeta in T, RLN |- *.
    destruct (r <=? 0) eqn:R0; [exact T|].
    apply Z.leb_gt in R0. specialize (RLN R0).
    destruct (Z.of_nat (length acc) + r <? len) eqn:RL; [| exact T].
    apply Z.ltb_lt in RL.
    eapply evt_cut; [exact T|]. intros ms' HI'. cbv beta in HI'.
    apply IH; [exact HI'| exact WF'| rewrite length_app, Nat2Z.inj_add; lia| rewrite length_app, Nat2Z.inj_add; lia].
  Qed.

   
  Lemma load_loop_evt : forall acc s e ms, I acc s e ms -> SysState.sys_wf s -> Z.of_nat (length acc) < len ->
    evt segs (fun ms' => let '(r, acc', s', e') := load_run (S (Z.to_nat len)) fd len acc s e in E r acc' s' e' ms') ms.
  Proof using TURN.
    intros acc s e ms HI WF HL. apply load_loop_evt_fuel; [exact HI| exact WF| exact HL| lia].
  Qed.
End LoadEvt.
