(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface InflateState Inflate InflateApi2 Api14.
Import -(notations) ZIface InflateState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.    
Import ListNotations.
Open Scope Z_scope.



Definition icopy_win14 (st : inflate_state) (g : Z -> Z) : arr :=
  arr_blit (iarr_u8_of g 0 (shl32 1 (is_wbits st))) 0 (is_window st) 0 (is_whave st).



Definition icopy_k2 (st : inflate_state) (b : Prog.blk) {St : Type} (r2 : option (Prog.blk * (Z -> Z)))
    (hooks : zhooks St) : SM St (option inflate_state * Z) :=
  match r2 with
  | None => sbind (zfree hooks b) (fun _ => sret (None, Z_MEM_ERROR))
  | Some (wb, g) =>
      sret (Some (iset_window (iset_window_blk (iset_self_blk st b) (Some wb)) (icopy_win14 st g)), Z_OK)
  end.

 
Definition icopy_k (st : inflate_state) {St : Type} (r : option (Prog.blk * (Z -> Z))) (hooks : zhooks St)
    : SM St (option inflate_state * Z) :=
  match r with
  | None => sret (None, Z_MEM_ERROR)
  | Some (b, _) =>
      match is_window_blk st with
      | Some _ => sbind (zalloc hooks (shl32 1 (is_wbits st)) 1) (fun r2 => icopy_k2 st b r2 hooks)
      | None => sret (Some (iset_self_blk st b), Z_OK)
      end
  end.

 
Lemma icopy_splitA : forall {St : Type} (hooks : zhooks St) (st : inflate_state), Inflate.inflateStateCheck st = false ->
  Api14.inflateCopy14_m hooks st = sbind (zalloc hooks 1 SIZEOF_inflate_state) (fun r => icopy_k st r hooks).
Proof. intros St hooks st E. unfold Api14.inflateCopy14_m. rewrite E. reflexivity. Qed.

 
Lemma icopy_k_winA : forall {St : Type} (hooks : zhooks St) (st : inflate_state) b g w, is_window_blk st = Some w ->
  icopy_k st (Some (b, g)) hooks = sbind (zalloc hooks (shl32 1 (is_wbits st)) 1) (fun r2 => icopy_k2 st b r2 hooks).
Proof. intros St hooks st b g w E. unfold icopy_k. rewrite E. reflexivity. Qed.

 
Lemma icopy_k_nowinA : forall {St : Type} (hooks : zhooks St) (st : inflate_state) b g, is_window_blk st = None ->
  icopy_k st (Some (b, g)) hooks = sret (Some (iset_self_blk st b), Z_OK).
Proof. intros St hooks st b g E. unfold icopy_k. rewrite E. reflexivity. Qed.

 
Definition ick2_res (st : inflate_state) (b : Prog.blk) (r2 : option (Prog.blk * (Z -> Z))) : option inflate_state * Z :=
  match r2 with
  | None => (None, Z_MEM_ERROR)
  | Some (wb, g) => (Some (iset_window (iset_window_blk (iset_self_blk st b) (Some wb)) (icopy_win14 st g)), Z_OK)
  end.
Definition ick2_log (b : Prog.blk) (r2 : option (Prog.blk * (Z -> Z))) : list zev :=
  match r2 with None => [ZF b] | Some _ => [] end.

Lemma icopy_k2_runA : forall (req garb : Z -> Z -> Z) st b r2 t sc cf l,
  icopy_k2 st b r2 (hooksD req garb) (mkG t sc cf l) = Prog.MRet (ick2_res st b r2, mkG t sc cf (ick2_log b r2 ++ l)).
Proof. intros req garb st b r2 t sc cf l. destruct r2 as [[wb g]|]; reflexivity. Qed.

 
Definition ick_res (garb : Z -> Z -> Z) (st : inflate_state) (sc : Z) (cf : list Z) (t : Z)
    (r : option (Prog.blk * (Z -> Z)))
    : option inflate_state * Z :=
  match r with
  | None => (None, Z_MEM_ERROR)
  | Some (b, _) =>
      match is_window_blk st with
      | Some _ => if aef_bit sc (sched_ext cf) t then (None, Z_MEM_ERROR)
                  else (Some (iset_window (iset_window_blk (iset_self_blk st b) (Some (Z.to_N t)))
                                (icopy_win14 st (garb t))), Z_OK)
      | None => (Some (iset_self_blk st b), Z_OK)
      end
  end.
Definition ick_log (req : Z -> Z -> Z) (st : inflate_state) (sc : Z) (cf : list Z) (t : Z) (r : option (Prog.blk * (Z -> Z)))
    : list zev :=
  match r with
  | None => []
  | Some (b, _) =>
      match is_window_blk st with
      | Some _ => if aef_bit sc (sched_ext cf) t then [ZF b; ZD t] else [ZA (Z.to_N t) (req (shl32 1 (is_wbits st)) 1)]
      | None => []
      end
  end.
Definition ick_tick (st : inflate_state) (t : Z) (r : option (Prog.blk * (Z -> Z))) : Z :=
  match r with
  | Some _ => match is_window_blk st with Some _ => m32 (t + 1) | None => t end
  | None => t
  end.

Lemma icopy_k_runA : forall (req garb : Z -> Z -> Z) st r t sc cf l,
  icopy_k st r (hooksD req garb) (mkG t sc cf l)
  = Prog.MRet (ick_res garb st sc cf t r, mkG (ick_tick st t r) sc cf (ick_log req st sc cf t r ++ l)).
Proof.
  intros req garb st r t sc cf l. destruct r as [[b g]|]; [| reflexivity].
  unfold icopy_k, ick_res, ick_log, ick_tick. destruct (is_window_blk st) as [w|]; [| reflexivity].
  unfold sbind. cbn [hooksD zalloc zg_tick zg_sched32 zg_cfg zg_log].
  destruct (aef_bit sc (sched_ext cf) t); reflexivity.
Qed.
