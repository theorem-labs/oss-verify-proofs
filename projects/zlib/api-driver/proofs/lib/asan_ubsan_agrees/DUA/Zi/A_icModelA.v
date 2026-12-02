(* pc-inflate (ASan inflate API ring:        's ICOPY): the model side of inflateCopy's whole call, image free.
   ZLIB 1.4 EDITION (            ,           ): the row is Api14.inflateCopy14_m (the copy's window = the source's
   first whave bytes over the window grant's own bytes); [ick_res] takes the hooks' garbage function.
   Api14.inflateCopy14_m past its state check, cut at its state zalloc ([icopy_k], the continuation) and, when the
   source has a window, at the window's zalloc ([icopy_k2]); the two continuations' runs under the logging hooks at any
   ghost log (ZLiftSplitA.zliftD_splitA's premises): [icopy_k2] frees the state when the window is refused and ticks
   nothing; [icopy_k] ticks once when there is a window. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface InflateState Inflate InflateApi2 Api14.
Import -(notations) ZIface InflateState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

(** zlib 1.4 (Api14.inflateCopy14_m): the copy's window is the source's first [whave] bytes over the window grant's own
    bytes [g] *)
Definition icopy_win14 (st : inflate_state) (g : Z -> Z) : arr :=
  arr_blit (iarr_u8_of g 0 (shl32 1 (is_wbits st))) 0 (is_window st) 0 (is_whave st).

(** after the window's zalloc: refused, the state is freed; granted, the copy is the source with both block ids and
    the 1.4 window *)
Definition icopy_k2 (st : inflate_state) (b : Prog.blk) {St : Type} (r2 : option (Prog.blk * (Z -> Z)))
    (hooks : zhooks St) : SM St (option inflate_state * Z) :=
  match r2 with
  | None => sbind (zfree hooks b) (fun _ => sret (None, Z_MEM_ERROR))
  | Some (wb, g) =>
      sret (Some (iset_window (iset_window_blk (iset_self_blk st b) (Some wb)) (icopy_win14 st g)), Z_OK)
  end.

(** after the state's zalloc *)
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

(** inflateCopy14_m past its state check *)
Lemma icopy_splitA : forall {St : Type} (hooks : zhooks St) (st : inflate_state), Inflate.inflateStateCheck st = false ->
  Api14.inflateCopy14_m hooks st = sbind (zalloc hooks 1 SIZEOF_inflate_state) (fun r => icopy_k st r hooks).
Proof. intros St hooks st E. unfold Api14.inflateCopy14_m. rewrite E. reflexivity. Qed.

(** the continuation with a window, cut at the window's zalloc *)
Lemma icopy_k_winA : forall {St : Type} (hooks : zhooks St) (st : inflate_state) b g w, is_window_blk st = Some w ->
  icopy_k st (Some (b, g)) hooks = sbind (zalloc hooks (shl32 1 (is_wbits st)) 1) (fun r2 => icopy_k2 st b r2 hooks).
Proof. intros St hooks st b g w E. unfold icopy_k. rewrite E. reflexivity. Qed.

(** ... and without one *)
Lemma icopy_k_nowinA : forall {St : Type} (hooks : zhooks St) (st : inflate_state) b g, is_window_blk st = None ->
  icopy_k st (Some (b, g)) hooks = sret (Some (iset_self_blk st b), Z_OK).
Proof. intros St hooks st b g E. unfold icopy_k. rewrite E. reflexivity. Qed.

(** the window continuation's run: no tick; the free logged when refused *)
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

(** the state continuation's run: one tick and the window's zalloc logged when there is a window *)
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
