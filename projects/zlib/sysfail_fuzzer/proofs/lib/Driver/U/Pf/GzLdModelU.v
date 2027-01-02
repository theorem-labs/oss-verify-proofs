(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState ZHooksS GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
Import ListNotations.
Open Scope Z_scope.

 
Fixpoint load_pure (f : nat) (s : SysState.sysS) (e fd len : Z) (acc : list Z) : Z * list Z * SysState.sysS * Z :=
  match f with
  | O => (0, acc, s, e)
  | S f' =>
      let have := Z.of_nat (length acc) in
      let get := Z.min (len - have) GzReadM.GZ_LOAD_MAX in
      let '(((r, e'), bs), s') := SysState.sys_read s e fd get false in
      if r <=? 0 then (r, acc, s', e')
      else if have + r <? len then load_pure f' s' e' fd len (acc ++ bs)
      else (r, acc ++ bs, s', e')
  end.

Lemma gz_load_loop_pure : forall (garb : Z -> Z -> Z) (f : nat) (fd len : Z) (acc : list Z) (gh : ZHooksS.zgS),
  GzReadM.gz_load_loop (ZHooksS.hooksS garb) f fd len acc gh =
  let '(r, acc', s', e') := load_pure f (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh) fd len acc in
  Prog.MRet ((r, acc'), ZHooksS.mkGS (ZHooksS.gs_tick gh) (ZHooksS.gs_sched32 gh) (ZHooksS.gs_cfg gh) s' e'
                          (ZHooksS.gs_log gh)).
Proof.
  intros garb f. induction f as [|f IH]; intros fd len acc gh.
  - destruct gh. reflexivity.
  - cbn [GzReadM.gz_load_loop load_pure]. unfold ZIface.sbind. cbn [ZHooksS.gh_read ZHooksS.hooksS].
    unfold ZHooksS.sys_read_step.
    destruct (SysState.sys_read (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh) fd
                (Z.min (len - Z.of_nat (length acc)) GzReadM.GZ_LOAD_MAX) false) as [[[r e'] bs] s'] eqn:ER.
    cbn [Prog.mbind fst snd].
    destruct (r <=? 0) eqn:Er; [reflexivity|].
    destruct (Z.of_nat (length acc) + r <? len) eqn:EL; [|reflexivity].
    rewrite IH. reflexivity.
Qed.



Lemma gz_load_m_pure : forall (strerror_m : Z -> list Z)
    (gzerr : forall {G : Type}, ZHooksS.gzhooks G -> gzst -> Z -> option (list Z) -> ZIface.SM G gzst)
    (garb : Z -> Z -> Z) (g : gzst) (len : Z) (gh : ZHooksS.zgS),
  let '(r, bytes, s', e') := load_pure (S (Z.to_nat len)) (ZHooksS.gs_sys gh) 0 (gz_fd g) len [] in
  let gh' := ZHooksS.mkGS (ZHooksS.gs_tick gh) (ZHooksS.gs_sched32 gh) (ZHooksS.gs_cfg gh) s' e' (ZHooksS.gs_log gh) in
  let g0 := gz_set_again 0 g in
  GzReadM.gz_load_m strerror_m (@gzerr) (ZHooksS.hooksS garb) g len gh =
    if r <? 0 then
      if (e' =? 11) && negb (length bytes =? 0)%nat then Prog.MRet ((0, bytes, gz_set_again 1 g0), gh')
      else ZIface.sbind (gzerr (ZHooksS.hooksS garb) (if e' =? 11 then gz_set_again 1 g0 else g0) ZIface.Z_ERRNO
                           (Some (strerror_m e')))
             (fun g2 => ZIface.sret (-1, bytes, g2)) gh'
    else if r =? 0 then Prog.MRet ((0, bytes, gz_set_eof 1 g0), gh')
    else Prog.MRet ((0, bytes, g0), gh').
Proof.
  intros strerror_m gzerr garb g len gh.
  unfold GzReadM.gz_load_m. unfold ZIface.sbind at 1. cbn [ZHooksS.gh_set_errno ZHooksS.hooksS Prog.mbind].
  unfold ZIface.sbind at 1. rewrite gz_load_loop_pure. cbn [fst snd ZHooksS.gs_sys ZHooksS.gs_errno ZHooksS.gs_with
    ZHooksS.gs_tick ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_log].
  destruct (load_pure (S (Z.to_nat len)) (ZHooksS.gs_sys gh) 0 (gz_fd g) len []) as [[[r bytes] s'] e'] eqn:LP.
  cbn [Prog.mbind fst snd]. cbv beta iota.
  destruct (r <? 0) eqn:R0.
  - unfold ZIface.sbind at 1. cbn [ZHooksS.gh_errno ZHooksS.hooksS Prog.mbind ZHooksS.gs_errno fst snd].
    cbv beta iota.
    change SysState.EAGAIN with 11.
    destruct (e' =? 11); destruct (negb (length bytes =? 0)%nat); reflexivity.
  - destruct (r =? 0); reflexivity.
Qed.
