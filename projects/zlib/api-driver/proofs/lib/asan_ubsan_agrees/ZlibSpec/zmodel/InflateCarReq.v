(*                         (      's        model point on       's           ; REDEFINED        on       's
   correction). zlib 1.4's inflateReset sets wbits := reqbits and wrap := reqwrap (inflate.c, inflateReset ->
   inflateReset2 with the saved request), so CAR (InflateCarDef: CUIc on the head-erased state, WCL, wbits <= 15,
   WLOW) holds after it only if the requested PAIR satisfies what CAR asks of (wrap, wbits) about the pair alone.
   CARq says exactly that, BESIDE CAR: CAR itself is unchanged (about 190 texts cite InflateCarDef). NEW text, so
   none of them rebuilds.
   ONLY the pair: the first definition (WCL / WLOW read at a state with the pair moved into place) also read the
   CURRENT mode and window block, which inflate() changes on a windowBits-0 stream while reqbits stays 0, so it was
   not kept between calls (      ). WCL's other two facts at the POST state come from the reset itself: mode := HEAD
   (inflateResetKeep), and window_blk = None when wbits' = reqbits = 0 (inflateResetH frees a window whose wbits
   differs; when wbits = 0 already, CAR's own WCL says None).
   Who establishes it: the pair is written only by inflateInit2 / inflateReset2 (reqwrap := wrap, reqbits :=
   windowBits, the values CAR admits) and Api14.inflateValidate14_m (reqwrap changed exactly as wrap), so it is kept
   by every other step. Who uses it: the 1.4 reset / sync statements take `CAR ist` (in srep_inf) and `CARq ist`,
   and give srep_inf at the post-state; the arm level (DslSpec/OIdef's OI_D) carries CARq between calls. *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateInvW InflateCarDef.
Local Open Scope Z_scope.

(** CAR's (wrap, wbits) facts about the requested pair alone: SRNGq's wbits range (WBH), WCL's `wbits = 0 -> wrap
    <> 0`, `wbits <= 15`, and WLOW, each read at (reqwrap, reqbits) *)
Definition CARq (s : inflate_state) : Prop :=
  WBH (is_reqbits s)
  /\ (is_reqbits s = 0 -> is_reqwrap s <> 0)
  /\ is_reqbits s <= 15
  /\ (Z.land (is_reqwrap s) 3 = 0 -> is_reqwrap s = 0).

(**                                (      's arms 15 / 22): what ties wrap to the requested wrap. CAR and CARq do
    not give CAR after the hooked reset (wrap := reqwrap) or after 1.4's inflateSync (wrap := reqwrap, then masked,
    under the OLD flags): CARq leaves reqwrap unbounded above, and a gzip stream (old flags a header's value, so wrap
    in {2, 3, 6, 7}) needs the restored wrap to keep bit 1. Both facts hold in the model: reqwrap is written only by
    inflateInit2 / inflateReset2 (reqwrap := wrap, one of 0, 5, 6, 7) and by Api14.inflateValidate14_m (bit 2 of both
    wrap and reqwrap); the hooked reset sets wrap := reqwrap; inflateSync sets wrap := 0 or clears bit 2; inflate()
    never writes wrap.  The definition lives HERE, beside CARq (             ): the layer texts name it in their slot
    clause, and InflateCarrier14's closure would replay DeflInitLib's lia flag into them.  The lemmas that use it
    (car_resetH, car_sync14, carw_resetH, carw_sync14) are in InflateCarrier14. *)
(*                   (the CARw package, TEAM BOARD       ): the THIRD conjunct. zlib 1.4's inflateSync restores
   wrap from reqwrap (masked) when the old flags are not -1, so on its found path the model's and the twin's check
   must be tied at entry; with wrap = 0 they are not, and nothing excluded flags <> -1 there.
   The ruled fact is `is_wrap s = 0 -> is_flags s = -1`. It is stated here on wrap's LOW TWO BITS, which gives the
   ruled fact (wrap = 0 has them 0) and is kept by every row WITHOUT the carrier CAR: the ruled text alone is not
   kept by inflateValidate (clearing bit 2 of a wrap of 4 gives 0 under flags <> -1) nor by inflateSync's found
   path (it needs the low bits of the entry wrap to be not 0); only CAR's WLOW excludes those, and the arms' keep
   interfaces (zt_slot_ok_inf_keep, LibRepA.cars_step) take CARw's keep with no CAR at hand. With the low bits:
   inflateValidate changes bit 2 only; sync's `reqwrap & ~4` keeps them; the resets set flags := -1; inflate()
   writes flags only in HEAD behind `wrap & 1 <> 0` and in FLAGS (a gzip wrap: bit 1), InflateW0Frame.w0_inflate_car. *)
(*                   (            's        of         U-MODEL row 02's carrier): the FOURTH conjunct is the TABLE
   INVARIANT, not a wrap fact; the name CARw stays (every inflate slot already carries CARw and every store already
   supplies its step, so no slot statement changes).
   [CARt s] is spec/zmodel/InflateTabSame.TABS s (      ) SPELLED OUT: lencode is dynamic exactly when distcode is,
   and both are dynamic in mode CODELENS. It is convertible to TABS (InflateCarTabs.cart_tabs / carw_tabs give the
   reader); it is written here with its two matches because InflateTabSame stands on the kp frames, and a Require of
   it under this text would put that closure under every layer statement text. Who needs it: the ISSUED inflateCopy
   (the original images' arm 23) is the model's copy row only on such a state (DU/Zi/ZiCopyTabsU.issued_dist_cp).
   [ctq s t]: t has s's two table pointers, and s's mode or a mode other than CODELENS; CARt passes along ctq.
   (The name is ctq, not tq: InflateTabsCall has a Definition tq of the same body over TABS, and a Definition name
   is declared once in this tree.) *)
Definition CARt (s : inflate_state) : Prop :=
  (match is_lencode s with CDyn _ => true | _ => false end) = (match is_distcode s with CDyn _ => true | _ => false end)
  /\ (is_mode s = CODELENS ->
      (match is_lencode s with CDyn _ => true | _ => false end) = true
      /\ (match is_distcode s with CDyn _ => true | _ => false end) = true).

Definition ctq (s t : inflate_state) : Prop :=
  is_lencode t = is_lencode s /\ is_distcode t = is_distcode s /\ (is_mode t = is_mode s \/ is_mode t <> CODELENS).

Lemma ctq_refl : forall s, ctq s s.
Proof. intros s. refine (conj eq_refl (conj eq_refl (or_introl eq_refl))). Qed.

Lemma ctq_trans : forall s t u, ctq s t -> ctq t u -> ctq s u.
Proof.
  intros s t u (L1 & D1 & M1) (L2 & D2 & M2). unfold ctq. rewrite L2, D2.
  refine (conj L1 (conj D1 _)).
  destruct M2 as [M2|M2]; [| right; exact M2].
  destruct M1 as [M1|M1]; [left; rewrite M2; exact M1| right; rewrite M2; exact M1].
Qed.

Lemma cart_ctq : forall s t, ctq s t -> CARt s -> CARt t.
Proof.
  intros s t (L & D & M) [S C]. unfold CARt. rewrite L, D.
  split; [exact S|]. intros E. destruct M as [M|M]; [apply C; rewrite <- M; exact E| exfalso; exact (M E)].
Qed.

(** close [ctq s t] for a state t written with setters over s: the two pointers by computation, the mode the same or
    a constant other than CODELENS *)
Ltac ctq_c := unfold ctq; refine (conj _ (conj _ _));
  [ reflexivity | reflexivity
  | first [ left; reflexivity
          | right; let H := fresh "H" in intro H; lazy in H; discriminate H ] ].

Definition CARw (s : inflate_state) : Prop :=
  0 <= is_reqwrap s < 8
  /\ (is_wrap s = 0 \/ Z.land (is_wrap s) 3 = Z.land (is_reqwrap s) 3)
  /\ (Z.land (is_wrap s) 3 = 0 -> is_flags s = -1)
  /\ CARt s.
