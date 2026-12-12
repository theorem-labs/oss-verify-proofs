(* pc-inflate            (C4,           close-out staffing): INF_STUCK's model fact (DU/Zc/ZcU2StuckU). An inflate call
   at Z_NO_FLUSH that returns Z_OK used up its input or its output room, and moved at least one byte.
   - Part 1, the arms (InflateRc's okS / okcrush pattern): under Z_NO_FLUSH every leave of a dispatch with ret = Z_OK
     has have = 0 or left = 0. The leave sites: PULLBYTE (have = 0), LIT / MATCH (left = 0), COPY (the clipped copy is 0
     with length <> 0), NAME / COMMENT (the scan ran out of input), EXTRA (the copy took all of have), DONE / BAD
     (ret <> Z_OK), the Z_BLOCK / Z_TREES exits (closed under Z_NO_FLUSH).
   - Part 2, the loop: the fuel never runs out (InfcLoop's PHI, as InflateRc.iterK_rc), so the loop's SLeave is a leave.
   - Part 3, inflate_p: inf_leave_p's Z_OK needs the loop's ret Z_OK and in <> 0 or out <> 0.
   - Part 4, inflate_hm: InflateHmBridge.inflate_hm_bridge gives the same ZRet as inflate_p (or Z_MEM_ERROR). *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateGarb InflateInv InflateInvC InfcLoop InfcCall InflatePad
  InflatePHead InflateInvApi InflateInvCall InflateInvW InflateHmBridge HarnessFacts InflateRc InflateCall InflateCarDef
  GzHeader InflateHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees InflateFast InflateArms
  Inflate.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_InflateStuck () := KReplay.lz_vm "#$@3I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<InflateState8ivariant00!t/y2iw00C!t%uuck2HBC56Stdlib6ZArith6BinInt1Z3eqbC!uGx7is_mode!t+y3w_s!t$y4HEADI47Corelib4Init9Datatypes4bool!xr{4ares00!tK=unit!y<xate2AM!t#l;!t#&Arms8arm_HEAD!u,y5FLAGS!u0x9arm_!t,q!x]1TIME!w:}!t+p!yA1O!w7y6arm_O!w4z5EXLEN!y?}!t,q!u13TRA!u1~!t,p!{J1NA!{J~_!t+p!#:]0COMMENT!u2x;arm_!t/s!#:d1CRC!#7v}!t+o!u/06DICTID!u1x:arm_!t-r6ZIface:Z_NO_FLUSH!x?zDICT!x?}!t+p!#;+1YP!#;+~!t+o!zH1TYPEDO!zH}!t-r!u31STORE!|U~!t-r!#;60COPY_!u2x9!#6x$!t,o!{T1COPY!{T}!t+p!w:1TABLE!w:}!t,q!#=A0LENLEN!#Ejx;arm_!t/s!u508CODE!u6|<!yM%!t0r!{Z1LEN_!{Z}!t+p!u/03!#J/z7!u-&!#8&yLENEXT!#8&|!t-r!#@V2S!#@V~!t+o!#3l0DIST!w={;!u2'!w>|5MATCH!#8-|!t,q!}]2IT!}]~I!w8{CHECK!w8}!t,q!#3h3GTH!#3h~!t-p!#3h1ON!#K7}!t+p!{N1BAD!{N}B!#eXz3MEM!u,}!t'{!x:$SYNC!#k415Logic4True!#qFz3stk!t$y7st!#k1zuck8sth_wea!u3z9sth!#k5{!u5'!#j3yuck6sth!#i3x!v:'!#h0z!t-,!#g,x!wB'!#f'yuck;sth!#d~}!|h'!#c{x!wE%!#bvr!u44!#`py!t+&!#_my!v:&!#^h{!t-&!#]c{!{a%!#\_{!wC&!#[\y!u3&!#ZXzuck:st!#YR}!~w%!#XK~!wF&!#WHy!#9K$_!#8C~!#UA|!#3|'ST!yR}!#S8|!{b&!#R4z!xI'I!u2~!#P-z!yP,!#O%x!yP'!#M~x!w@&B!#GKz6st!#Kz|dispatch".
Local Open Scope Z_scope.
Local Open Scope am_scope.

Unset Lia Cache.

(* ======================================================================== *)
(** ** Part 1: the arms *)
(* ======================================================================== *)

(** a leave with ret = Z_OK has no input left or no output room *)
Definition stk (w : iw) : Prop := ir_ret (w_r w) = Z_OK -> ir_have (w_r w) = 0 \/ ir_left (w_r w) = 0.
Definition stS {A} (m : AM A) : Prop := forall w, match m w with ALeave w' => stk w' | _ => True end.

Lemma stS_bind : forall {A B} (m : AM A) (f : A -> AM B), stS m -> (forall a, stS (f a)) -> stS (abind m f).
Proof.
  intros A B m f Hm Hf w. unfold abind. specialize (Hm w). destruct (m w) as [a w'|w'|rc w']; [exact (Hf a w') | exact Hm | exact I].
Qed.
Lemma stS_if : forall {A} (b : bool) (m1 m2 : AM A), stS m1 -> stS m2 -> stS (if b then m1 else m2).
Proof. intros A [|] m1 m2 H1 H2; assumption. Qed.
(** a branch closed under Z_NO_FLUSH *)
Lemma stS_if_false : forall {A} (b : bool) (m1 m2 : AM A), b = false -> stS m2 -> stS (if b then m1 else m2).
Proof. intros A b m1 m2 -> H2. exact H2. Qed.

Lemma stS_aret : forall {A} (a : A), stS (aret a).
Proof. intros A a w. exact I. Qed.
Lemma stS_gs : forall {A} (f : inflate_state -> A), stS (gs f).
Proof. intros A f w. exact I. Qed.
Lemma stS_gc : forall {A} (f : icall -> A), stS (gc f).
Proof. intros A f w. exact I. Qed.
Lemma stS_gr : forall {A} (f : iregs -> A), stS (gr f).
Proof. intros A f w. exact I. Qed.
Lemma stS_agets : forall {A} (f : iw -> A), stS (agets f).
Proof. intros A f w. exact I. Qed.
Lemma stS_us : forall f, stS (us f).
Proof. intros f w. exact I. Qed.
Lemma stS_uc : forall f, stS (uc f).
Proof. intros f w. exact I. Qed.
Lemma stS_ur : forall f, stS (ur f).
Proof. intros f w. exact I. Qed.
Lemma stS_amodify : forall F, stS (amodify F).
Proof. intros F w. exact I. Qed.
Lemma stS_areturn : forall {A} rc, stS (@areturn A rc).
Proof. intros A rc w. exact I. Qed.

Lemma stS_PULLBYTE : stS PULLBYTE.
Proof.
  intros w. unfold PULLBYTE. destruct (Z.eqb_spec (ir_have (w_r w)) 0) as [E|E]; [intros _; left; exact E| exact I].
Qed.
Lemma stS_NEEDBITS_k : forall k n, stS (NEEDBITS_k k n).
Proof.
  induction k as [|k IH]; intros n; cbn [NEEDBITS_k]; [apply stS_aret|].
  apply stS_bind; [apply stS_gr|]. intros b. apply stS_if; [| apply stS_aret].
  apply stS_bind; [apply stS_PULLBYTE | intros _; apply IH].
Qed.
Lemma stS_NEEDBITS : forall n, stS (NEEDBITS n).
Proof. intros n. apply stS_NEEDBITS_k. Qed.
Lemma stS_BITS : forall n, stS (BITS n).
Proof. intros n. apply stS_gr. Qed.
Lemma stS_HOLD : stS HOLD.
Proof. apply stS_gr. Qed.
Lemma stS_DROPBITS : forall n, stS (DROPBITS n).
Proof. intros n. apply stS_ur. Qed.
Lemma stS_INITBITS : stS INITBITS.
Proof. apply stS_ur. Qed.
Lemma stS_BYTEBITS : stS BYTEBITS.
Proof. apply stS_ur. Qed.
Lemma stS_set_mode : forall m, stS (set_mode m).
Proof. intros m. apply stS_us. Qed.
Lemma stS_set_msg : forall m, stS (set_msg m).
Proof. intros m. apply stS_uc. Qed.
Lemma stS_go_bad : forall m, stS (go_bad m).
Proof. intros m. unfold go_bad. apply stS_bind; [apply stS_set_msg | intros _; apply stS_set_mode]. Qed.
Lemma stS_set_adler_check : forall v, stS (set_adler_check v).
Proof. intros v. unfold set_adler_check. apply stS_bind; [apply stS_us | intros _; apply stS_uc]. Qed.
Lemma stS_DECODE_k : forall k p index need, stS (DECODE_k k p index need).
Proof.
  induction k as [|k IH]; intros p index need; cbn [DECODE_k].
  - apply stS_bind; [apply stS_HOLD | intros h; apply stS_gs].
  - apply stS_bind; [apply stS_HOLD | intros h]. apply stS_bind; [apply stS_gr | intros b]. apply stS_bind; [apply stS_gs | intros here].
    apply stS_if; [apply stS_aret|]. apply stS_bind; [apply stS_PULLBYTE | intros _; apply IH].
Qed.
Lemma stS_DECODE1 : forall p n, stS (DECODE1 p n).
Proof. intros. apply stS_DECODE_k. Qed.
Lemma stS_DECODE2 : forall p l, stS (DECODE2 p l).
Proof. intros. apply stS_DECODE_k. Qed.
Lemma stS_crc_input : forall copy, stS (crc_input copy).
Proof. intros copy w. exact I. Qed.
Lemma stS_CRC2 : forall v, stS (CRC2 v).
Proof. intros v. apply stS_us. Qed.
Lemma stS_CRC4 : forall v, stS (CRC4 v).
Proof. intros v. apply stS_us. Qed.

(** DONE / BAD: ret set to a code other than Z_OK, then the leave *)
Lemma stS_set_ret_leave : forall {A} rc, rc <> Z_OK -> stS (ur (fun r => irset_ret r rc) ;; @aleave A).
Proof. intros A rc H w. unfold abind, ur, aleave, stk. cbn. destruct (w_r w); cbn. intros E. contradiction. Qed.

(** LIT / MATCH: no output room *)
Lemma stS_left_leave : forall (K : iregs -> AM unit), (forall r, stS (K r)) ->
  stS (do r <- gr (fun r => r) ; if ir_left r =? 0 then aleave else K r).
Proof.
  intros K HK w. unfold abind, gr. destruct (Z.eqb_spec (ir_left (w_r w)) 0) as [E|E].
  - intros _. right. exact E.
  - exact (HK _ w).
Qed.

Lemma stS_match_copy_step : forall from copy,
  stS (fun w => let '(ob, put, _, _) := match_copy (is_window (w_s w)) (ic_outbuf (w_c w), ir_put (w_r w), from, copy) in
                ARun tt (wset_r (wset_c w (icset_outbuf (w_c w) ob)) (irset_put (w_r w) put))).
Proof. intros from copy w. cbv beta. destruct (match_copy _ _) as [[[ob put] x3] x4]. exact I. Qed.

Create HintDb stdb discriminated.
#[export] Hint Resolve stS_aret stS_gs stS_gc stS_gr stS_agets stS_us stS_uc stS_ur stS_amodify stS_areturn stS_PULLBYTE
  stS_NEEDBITS_k stS_NEEDBITS stS_BITS stS_HOLD stS_DROPBITS stS_INITBITS stS_BYTEBITS stS_set_mode stS_set_msg stS_go_bad
  stS_set_adler_check stS_DECODE_k stS_DECODE1 stS_DECODE2 stS_crc_input stS_CRC2 stS_CRC4 stS_match_copy_step : stdb.

Ltac st1 :=
  lazymatch goal with
  | |- stS (abind (ur (fun r => irset_ret r ?rc)) (fun _ => aleave)) =>
      apply stS_set_ret_leave; unfold Z_OK, Z_STREAM_END, Z_DATA_ERROR; discriminate
  | |- stS (abind (gr (fun r => r)) (fun r => if ir_left r =? 0 then aleave else _)) =>
      apply stS_left_leave; intros ?
  | |- stS (abind _ _) => apply stS_bind; [ | intros ? ]
  | |- stS (if ?c then _ else _) =>
      first [ apply stS_if_false; [ first [ reflexivity | destruct (iv_flush_exits _); reflexivity ] | ]
            | apply stS_if ]
  | |- stS (match ?x with _ => _ end) => destruct x
  | |- stS _ => solve [auto 2 with stdb nocore]
  end.
Ltac stcrush := repeat st1.

Section Arms.
  Variable iv : ivariant.

  Lemma stS_aux : forall f, stS (aux iv f).
  Proof. intros f. unfold aux. destruct (iv_aux iv); [apply stS_us | apply stS_aret]. Qed.
  Lemma stS_set_back : forall v, stS (set_back iv v).
  Proof. intros v. apply stS_aux. Qed.
  Lemma stS_add_back : forall v, stS (add_back iv v).
  Proof. intros v. apply stS_aux. Qed.
  Hint Resolve stS_aux stS_set_back stS_add_back : stdb.

  Lemma st_DONE : stS arm_DONE.
  Proof. unfold arm_DONE. stcrush. Qed.
  Hint Resolve st_DONE : stdb.
  Lemma st_LENGTH : stS arm_LENGTH.
  Proof. unfold arm_LENGTH. stcrush. Qed.
  Hint Resolve st_LENGTH : stdb.
  Lemma st_CHECK : stS arm_CHECK.
  Proof. unfold arm_CHECK. stcrush. Qed.
  Hint Resolve st_CHECK : stdb.
  Lemma st_LIT : stS arm_LIT.
  Proof. unfold arm_LIT. stcrush. Qed.
  Hint Resolve st_LIT : stdb.
  Lemma st_MATCH : stS (arm_MATCH iv).
  Proof. unfold arm_MATCH. stcrush. Qed.
  Hint Resolve st_MATCH : stdb.
  Lemma st_DISTEXT : stS (arm_DISTEXT iv).
  Proof. unfold arm_DISTEXT. stcrush. Qed.
  Hint Resolve st_DISTEXT : stdb.
  Lemma st_DIST : stS (arm_DIST iv).
  Proof. unfold arm_DIST. stcrush. Qed.
  Hint Resolve st_DIST : stdb.
  Lemma st_LENEXT : stS (arm_LENEXT iv).
  Proof. unfold arm_LENEXT. stcrush. Qed.
  Hint Resolve st_LENEXT : stdb.
  Lemma st_LEN : stS (arm_LEN iv).
  Proof. unfold arm_LEN. stcrush. Qed.
  Hint Resolve st_LEN : stdb.
  Lemma st_LEN_ : stS (arm_LEN_ iv).
  Proof. unfold arm_LEN_. stcrush. Qed.
  Hint Resolve st_LEN_ : stdb.
  Lemma st_set_lens : forall i v, stS (set_lens i v).
  Proof. intros. unfold set_lens. apply stS_us. Qed.
  Hint Resolve st_set_lens : stdb.
  Lemma st_lens_repeat : forall c l, stS (lens_repeat c l).
  Proof. intros. unfold lens_repeat. apply stS_us. Qed.
  Hint Resolve st_lens_repeat : stdb.
  Lemma st_codelens_body : stS codelens_body.
  Proof. unfold codelens_body. stcrush. Qed.
  Hint Resolve st_codelens_body : stdb.
  Lemma st_codelens_while : forall k, stS (codelens_while k).
  Proof. induction k as [|k IH]; cbn [codelens_while]; stcrush. Qed.
  Hint Resolve st_codelens_while : stdb.
  Lemma st_CODELENS : stS (arm_CODELENS iv Z_NO_FLUSH).
  Proof. unfold arm_CODELENS. stcrush. Qed.
  Hint Resolve st_CODELENS : stdb.
  Lemma st_lenlens_while1 : forall k, stS (lenlens_while1 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while1]; stcrush. Qed.
  Hint Resolve st_lenlens_while1 : stdb.
  Lemma st_lenlens_while2 : forall k, stS (lenlens_while2 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while2]; stcrush. Qed.
  Hint Resolve st_lenlens_while2 : stdb.
  Lemma st_LENLENS : stS (arm_LENLENS iv Z_NO_FLUSH).
  Proof. unfold arm_LENLENS. stcrush. Qed.
  Hint Resolve st_LENLENS : stdb.
  Lemma st_TABLE : stS (arm_TABLE iv Z_NO_FLUSH).
  Proof. unfold arm_TABLE. stcrush. Qed.
  Hint Resolve st_TABLE : stdb.

  (** COPY: the clipped copy is 0 only with no input or no output room (length <> 0 here) *)
  Lemma copy_clip0 : forall L h l, L <> 0 -> (if l <? (if h <? L then h else L) then l else (if h <? L then h else L)) = 0 ->
    h = 0 \/ l = 0.
  Proof.
    intros L h l HL H. destruct (Z.ltb_spec h L) as [H1|H1].
    - destruct (Z.ltb_spec l h) as [H2|H2]; [right; exact H | left; exact H].
    - destruct (Z.ltb_spec l L) as [H2|H2]; [right; exact H | exfalso; exact (HL H)].
  Qed.
  Lemma st_COPY : stS arm_COPY.
  Proof.
    unfold arm_COPY. apply stS_bind; [apply stS_gs| intros s]. cbn zeta.
    destruct (Z.eqb_spec (is_length s) 0) as [L0|L0]; cbn [negb]; [apply stS_set_mode|].
    intros w. unfold abind at 1, gr. cbv beta.
    match goal with |- context [if ?c =? 0 then aleave else ?K] =>
      destruct (Z.eqb_spec c 0) as [C0|C0];
      [ intros _; exact (copy_clip0 _ _ _ L0 C0)
      | lazymatch goal with |- match ?m ?w' with _ => _ end => assert (HK : stS m) by stcrush; exact (HK w') end ]
    end.
  Qed.
  Hint Resolve st_COPY : stdb.
  Lemma st_COPY_ : stS arm_COPY_.
  Proof. unfold arm_COPY_. stcrush. Qed.
  Hint Resolve st_COPY_ : stdb.
  Lemma st_STORED : stS (arm_STORED iv Z_NO_FLUSH).
  Proof. unfold arm_STORED. stcrush. Qed.
  Hint Resolve st_STORED : stdb.
  Lemma st_TYPEDO : stS (arm_TYPEDO iv Z_NO_FLUSH).
  Proof. unfold arm_TYPEDO. stcrush. Qed.
  Hint Resolve st_TYPEDO : stdb.
  Lemma st_TYPE : stS (arm_TYPE iv Z_NO_FLUSH).
  Proof. unfold arm_TYPE. stcrush. Qed.
  Hint Resolve st_TYPE : stdb.
  Lemma st_DICT : stS (arm_DICT iv Z_NO_FLUSH).
  Proof. unfold arm_DICT. stcrush. Qed.
  Hint Resolve st_DICT : stdb.
  Lemma st_DICTID : stS (arm_DICTID iv Z_NO_FLUSH).
  Proof. unfold arm_DICTID. stcrush. Qed.
  Hint Resolve st_DICTID : stdb.
  Lemma st_HCRC : stS arm_HCRC.
  Proof. unfold arm_HCRC. stcrush. Qed.
  Hint Resolve st_HCRC : stdb.
  Lemma st_HEAD : stS (arm_HEAD iv).
  Proof. unfold arm_HEAD. stcrush. Qed.
  Hint Resolve st_HEAD : stdb.
  Lemma st_BAD : stS arm_BAD.
  Proof. unfold arm_BAD. stcrush. Qed.
  Hint Resolve st_BAD : stdb.
  Lemma st_MEM : stS arm_MEM.
  Proof. unfold arm_MEM. stcrush. Qed.
  Hint Resolve st_MEM : stdb.
  Lemma st_SYNC : stS arm_SYNC.
  Proof. unfold arm_SYNC. stcrush. Qed.
  Hint Resolve st_SYNC : stdb.
End Arms.

(* ------------------------------------------------------------------------ *)
(** The gzip header chain FLAGS -> TIME -> OS -> EXLEN -> EXTRA -> NAME -> COMMENT -> HCRC: NAME / COMMENT's scan uses all of
    have only when have fits in 32 bits, so these arms carry that bound (HB) from the dispatch's entry *)
(* ------------------------------------------------------------------------ *)

Definition HB (w : iw) : Prop := 0 <= ir_have (w_r w) < 2 ^ 32.
Definition stHS {A} (m : AM A) : Prop :=
  forall w, HB w -> match m w with ARun _ w' => HB w' | ALeave w' => stk w' | ARet _ _ => True end.

Lemma stHS_bind : forall {A B} (m : AM A) (f : A -> AM B), stHS m -> (forall a, stHS (f a)) -> stHS (abind m f).
Proof.
  intros A B m f Hm Hf w HW. unfold abind. specialize (Hm w HW).
  destruct (m w) as [a w'|w'|rc w']; [exact (Hf a w' Hm) | exact Hm | exact I].
Qed.
Lemma stHS_if : forall {A} (b : bool) (m1 m2 : AM A), stHS m1 -> stHS m2 -> stHS (if b then m1 else m2).
Proof. intros A [|] m1 m2 H1 H2; assumption. Qed.
Lemma stHS_aret : forall {A} (a : A), stHS (aret a).
Proof. intros A a w HW. exact HW. Qed.
Lemma stHS_gs : forall {A} (f : inflate_state -> A), stHS (gs f).
Proof. intros A f w HW. exact HW. Qed.
Lemma stHS_gr : forall {A} (f : iregs -> A), stHS (gr f).
Proof. intros A f w HW. exact HW. Qed.
Lemma stHS_aget : stHS aget.
Proof. intros w HW. exact HW. Qed.
Lemma stHS_us : forall f, stHS (us f).
Proof. intros f w HW. exact HW. Qed.
Lemma stHS_uc : forall f, stHS (uc f).
Proof. intros f w HW. exact HW. Qed.
Lemma stHS_ur : forall f, (forall r, 0 <= ir_have r < 2 ^ 32 -> 0 <= ir_have (f r) < 2 ^ 32) -> stHS (ur f).
Proof. intros f H w HW. exact (H _ HW). Qed.
Lemma stHS_PULLBYTE : stHS PULLBYTE.
Proof.
  intros w HW. unfold PULLBYTE. destruct (Z.eqb_spec (ir_have (w_r w)) 0) as [E|E]; [intros _; left; exact E|].
  unfold HB. cbn. apply wrap32_range.
Qed.
Lemma stHS_NEEDBITS_k : forall k n, stHS (NEEDBITS_k k n).
Proof.
  induction k as [|k IH]; intros n; cbn [NEEDBITS_k]; [apply stHS_aret|].
  apply stHS_bind; [apply stHS_gr|]. intros b. apply stHS_if; [| apply stHS_aret].
  apply stHS_bind; [apply stHS_PULLBYTE | intros _; apply IH].
Qed.
Lemma stHS_NEEDBITS : forall n, stHS (NEEDBITS n).
Proof. intros n. apply stHS_NEEDBITS_k. Qed.
Lemma stHS_HOLD : stHS HOLD.
Proof. apply stHS_gr. Qed.
Lemma stHS_BITS : forall n, stHS (BITS n).
Proof. intros n. apply stHS_gr. Qed.
Lemma stHS_DROPBITS : forall n, stHS (DROPBITS n).
Proof. intros n. apply stHS_ur. intros [] H. exact H. Qed.
Lemma stHS_INITBITS : stHS INITBITS.
Proof. apply stHS_ur. intros [] H. exact H. Qed.
Lemma stHS_set_mode : forall m, stHS (set_mode m).
Proof. intros m. apply stHS_us. Qed.
Lemma stHS_set_msg : forall m, stHS (set_msg m).
Proof. intros m. apply stHS_uc. Qed.
Lemma stHS_go_bad : forall m, stHS (go_bad m).
Proof. intros m. unfold go_bad. apply stHS_bind; [apply stHS_set_msg | intros _; apply stHS_set_mode]. Qed.
Lemma stHS_set_adler_check : forall v, stHS (set_adler_check v).
Proof. intros v. unfold set_adler_check. apply stHS_bind; [apply stHS_us | intros _; apply stHS_uc]. Qed.
Lemma stHS_crc_input : forall copy, stHS (crc_input copy).
Proof. intros copy w HW. exact HW. Qed.
Lemma stHS_CRC2 : forall v, stHS (CRC2 v).
Proof. intros v. apply stHS_us. Qed.
Lemma stHS_CRC4 : forall v, stHS (CRC4 v).
Proof. intros v. apply stHS_us. Qed.

(** NAME / COMMENT's scan: a scan that ends on a non-zero byte has used all of have *)
Lemma scan_loop : forall input next have (k : nat) c l, 0 <= c -> c + Z.of_nat k = have -> have < 2 ^ 32 ->
  let r := loopZ (Z.of_nat k)
             (fun cl : Z * Z => let '(copy, _) := cl in
                let len := arr_get input (next + copy) in
                let copy := wrap32 (copy + 1) in
                (negb (len =? 0) && (copy <? have), (copy, len))) (c, l) in
  snd r <> 0 -> fst r = have.
Proof.
  intros input next have k. induction k as [|k IH]; intros c l C0 Ck H32; cbv zeta.
  - rewrite loopZ_le0 by lia. cbn [fst snd]. intros _. lia.
  - rewrite loopZ_step by lia. rewrite (wrap32_id (c + 1)) by lia.
    destruct (negb (arr_get input (next + c) =? 0) && (c + 1 <? have)) eqn:G.
    + replace (Z.of_nat (S k) - 1) with (Z.of_nat k) by lia. apply IH; lia.
    + cbn [fst snd]. intros NZ. apply Bool.andb_false_iff in G. destruct G as [G|G].
      * apply Bool.negb_false_iff in G. apply Z.eqb_eq in G. contradiction.
      * apply Z.ltb_ge in G. lia.
Qed.
Lemma scan_zero_all : forall input next have, 0 < have < 2 ^ 32 ->
  snd (scan_zero input next have) <> 0 -> fst (scan_zero input next have) = have.
Proof.
  intros input next have H. unfold scan_zero.
  pose proof (scan_loop input next have (Z.to_nat have) 0 0 ltac:(lia) ltac:(lia) ltac:(lia)) as X. cbv zeta in X.
  rewrite Z2Nat.id in X by lia. cbv zeta. exact X.
Qed.

Lemma nl_ok : forall flag w, HB w ->
  match name_like flag w with
  | ARun false w' => ir_have (w_r w') = 0 | ARun true w' => HB w' | ALeave w' => stk w' | ARet _ _ => True
  end.
Proof.
  intros flag w HW. unfold name_like, abind at 1, gs. cbv beta.
  destruct (negb (Z.land (is_flags (w_s w)) flag =? 0)); [| exact HW].
  unfold abind at 1, gr. cbv beta. destruct (Z.eqb_spec (ir_have (w_r w)) 0) as [E|E]; [exact E|].
  unfold abind at 1, aget. cbv beta.
  destruct (scan_zero (ic_input (w_c w)) (ir_next (w_r w)) (ir_have (w_r w))) as [copy len] eqn:SC.
  assert (SA : len <> 0 -> copy = ir_have (w_r w)).
  { intros NZ. pose proof (scan_zero_all (ic_input (w_c w)) (ir_next (w_r w)) (ir_have (w_r w))) as X.
    rewrite SC in X. cbn [fst snd] in X. apply X; [unfold HB in HW; lia| exact NZ]. }
  unfold abind at 1. destruct (hcrc_on (w_s w)); cbn [crc_input aret];
    unfold abind, ur; cbn [w_r w_s w_c wset_r wset_s]; destruct (Z.eqb_spec len 0) as [L0|L0]; cbn [negb aret];
    first [ unfold HB; cbn; apply wrap32_range
          | cbn; rewrite (SA L0), Z.sub_diag; reflexivity ].
Qed.

(** the bool-guarded leave: [do ok <- X ; if ok then K else aleave], where X answers false only with have = 0 *)
Definition XB (X : AM bool) (w : iw) : Prop :=
  match X w with
  | ARun false w' => ir_have (w_r w') = 0 | ARun true w' => HB w' | ALeave w' => stk w' | ARet _ _ => True
  end.
Lemma stHS_bool_leave_at : forall (X : AM bool) (K : AM unit) w, XB X w -> stHS K ->
  match (do ok <- X ; if ok then K else aleave) w with ARun _ w' => HB w' | ALeave w' => stk w' | ARet _ _ => True end.
Proof.
  intros X K w HX HK. unfold XB in HX. unfold abind. destruct (X w) as [[|] w'|w'|rc w'].
  - exact (HK w' HX).
  - intros _. left. exact HX.
  - exact HX.
  - exact I.
Qed.

Create HintDb sthdb discriminated.
#[export] Hint Resolve stHS_aret stHS_gs stHS_gr stHS_aget stHS_us stHS_uc stHS_PULLBYTE stHS_NEEDBITS_k stHS_NEEDBITS
  stHS_HOLD stHS_BITS stHS_DROPBITS stHS_INITBITS stHS_set_mode stHS_set_msg stHS_go_bad stHS_set_adler_check
  stHS_crc_input stHS_CRC2 stHS_CRC4 : sthdb.

Ltac sth1 :=
  lazymatch goal with
  | |- stHS (abind _ _) => apply stHS_bind; [ | intros ? ]
  | |- stHS (if ?c then _ else _) => apply stHS_if
  | |- stHS (match ?x with _ => _ end) => destruct x
  | |- stHS (ur _) => apply stHS_ur; intros ? ?; cbn; first [ assumption | apply wrap32_range ]
  | |- stHS _ => solve [auto 2 with sthdb nocore]
  end.
Ltac sthcrush := repeat sth1.

Lemma sth_HCRC : stHS arm_HCRC.
Proof. unfold arm_HCRC. sthcrush. Qed.
Lemma sth_COMMENT : stHS arm_COMMENT.
Proof. intros w HW. unfold arm_COMMENT. apply stHS_bool_leave_at; [exact (nl_ok 4096 w HW)|]. sthcrush. apply sth_HCRC. Qed.
Lemma sth_NAME : stHS arm_NAME.
Proof. intros w HW. unfold arm_NAME. apply stHS_bool_leave_at; [exact (nl_ok 2048 w HW)|]. sthcrush. apply sth_COMMENT. Qed.
Lemma sth_EXTRA : stHS arm_EXTRA.
Proof.
  intros w HW. unfold arm_EXTRA, abind at 1, gs. cbv beta. apply stHS_bool_leave_at; [| sthcrush; apply sth_NAME].
  unfold XB. destruct (negb (Z.land (is_flags (w_s w)) 1024 =? 0)); [| exact HW].
  unfold abind at 1, gr. cbv beta zeta.
  destruct w as [s0 c0 r0]. cbn [w_r w_s w_c] in *. unfold HB in HW. cbn [w_r] in HW.
  destruct (Z.ltb_spec (ir_have r0) (is_length s0)) as [HL|HL].
  - destruct (Z.eqb_spec (ir_have r0) 0) as [C0|C0]; cbn [negb].
    + unfold abind, aret. cbn. destruct (Z.eqb_spec (is_length s0) 0) as [L0|L0]; cbn [negb]; [exact HW| exact C0].
    + destruct (hcrc_on s0); unfold abind, crc_input, aret, ur, us; cbn;
        destruct (Z.eqb_spec (wrap32 (is_length s0 - ir_have r0)) 0) as [L0|L0]; cbn [negb];
        first [ unfold HB; cbn; apply wrap32_range | cbn; rewrite Z.sub_diag; reflexivity ].
  - destruct (Z.eqb_spec (is_length s0) 0) as [C0|C0]; cbn [negb].
    + unfold abind, aret. cbn. rewrite C0. cbn [negb Z.eqb]. exact HW.
    + destruct (hcrc_on s0); unfold abind, crc_input, aret, ur, us; cbn; rewrite Z.sub_diag; cbn [negb Z.eqb wrap32];
        unfold HB; cbn; apply wrap32_range.
Qed.

Lemma sth_EXLEN : stHS arm_EXLEN.
Proof. unfold arm_EXLEN. sthcrush. apply sth_EXTRA. Qed.
Lemma sth_OS : stHS arm_OS.
Proof. unfold arm_OS. sthcrush. apply sth_EXLEN. Qed.
Lemma sth_TIME : stHS arm_TIME.
Proof. unfold arm_TIME. sthcrush. apply sth_OS. Qed.
Lemma sth_FLAGS : stHS arm_FLAGS.
Proof. unfold arm_FLAGS. sthcrush. apply sth_TIME. Qed.

Lemma sth_weak : forall {A} (m : AM A), stHS m -> forall w, HB w -> match m w with ALeave w' => stk w' | _ => True end.
Proof. intros A m H w HW. specialize (H w HW). destruct (m w); [exact I| exact H| exact I]. Qed.

(** the switch: every leave at Z_NO_FLUSH, from a record whose have fits in 32 bits *)
Theorem dispatch_stuck : forall iv w, HB w ->
  match dispatch iv Z_NO_FLUSH w with ALeave w' => stk w' | _ => True end.
Proof.
  ltac2:(KReplay.run1z (kr_t_InflateStuck ()) [] "#&Fbp%1p%2p'2g0000g001Qg002lf0O1g004ES10g004bS11g006@S12f1O1O1S13g007ZO2S14g0095S15Q15g009US16g00;2S17p-0!s<%;RS18Q17O1f0g00<kS19f4O1Q15Q!s?&Q10Q11Q12f3!t1%:g00>IS1;O2g00?eS1<!sU3:g00ADS1=O2S1>g00B_S1?!sL7D=S1@!so$EVS1A!sI7G2S1B!sI$HNS1C!sI7ImS1D!sI$KIS1E!sI7LhS1F!sI$NCS1G!sI7OaS1H!sI$Q?S1I!sI7R`S1J!sI$T;S1K!sI7UYS1L!sI$W6S1Mf4g00XVS1NO2!sU7Z1S1O!sU$[LS1Pf4Q!sP;\jS1Q!sP$^ES1R!sP>_cS1S!sP$a@S1T!sP>b`S1U!sP$d=S1V!sP>e]S1W!sP$g9S1X!sI7hXS1Y!sI$j3S1Z!sI7kQS1[!sI$lmS1\!t>>nLS1]!sP$ojS1^!sP=11KS1_O2g012jS1`!sP>4LS1a!sP$5gS1b!{O7:g017ES1c!sM$8_S1d!sM;:<S1e!sM$;YS1f!sM;=9S1g!sM$>TS1h!sM;@2S1i!sM$APS1j!sM;C1S1k!sM$DMS1l!sM;ElS1m!sM$GFS1n!sI7HcS1o!sI$J?S1p!sI7K^S1q!sI$M;S1r!sI7N[S1s!sI$P6S1t!sI7QTS1u!sI$RnS1v!sI7TKS1w!sI$UeS1xg01WBS1yn010!s#$20000!s4h1!s4~!s4~!s4~!s4pf3O1g01X`S1zg01Y<S1{f0O1Q1zi201xi211ai222w0i232w'i242rcn1011200003201211221012!s3$4122f0g01ZVf3f2O2!yL$1Q12f2O1O1Q1;!~L&5Q16Q!#:{&!yz'f0Q!#:>4!sd$4!#:m$|Q1=O2Q!#:=4|Q1@O2S1}Q!#:64|Q1BO2Q!#:+4|Q1DO2Q!#9z4|Q1FO2Q!#9p4|Q1HO2Q!#9f4|Q1JO2Q!#9\4|Q1LO2Q1Mf5!#5A7|Q1OO2Q1P!sF=QO2Q1R!sF=SO2Q1T!sF=UO2Q1V!sF=WO2Q!#8s4|Q1YO2Q!#8i4|Q1[O2Q1\!sx=]O2Q1^!sF=_O2Q1`!sF=aO2Q1bf5O1!sC6cO2Q1d!sC:eO2Q1f!sC:gO2Q1h!sC:iO2Q1j!sC:kO2Q1l!sC:mO2Q!#7]4|Q1oO2Q!#7S4|Q1qO2Q!#7I4|Q1sO2Q!#7?4|Q1uO2Q!#754|Q1wO2Q1xQ!#6~~!#6~~!#6~~!#6~~!#6~X!#>@$zQ!#6f'!#6JG\4S1~Q17Q1<g01]Sf3f2O5Q1>!x}$!#6G;!#5z31Q12f5O1O1S20Q1@O2!#6'420Q1BO2S21!#6-420!#6-920!#6-920!#6-920!#6-920!#6-'6!~|720!#6-'!sF<!#6-%!sF<!#6-%!sF<!#6-%!sF<!#6-720!#6-920!#6-'!sx<!#6-%!sF<!#6-%!sF<!#6-%6O1!sC6!#6-%!sC9!#6-%!sC9!#6-%!sC9!#6-%!sC9!#6-%!sC9!#6-720!#6-920!#6-920!#6-920!#6-920!#6-~!#6-~!#6-~!#6-~!#6-S!#<Q$!#5xOQ!#5s%?g01_3f4f3O5Q1}!xj$!#5s;!#DS31Q12f6!#5s$2!#D_922Q1DO2S23!#5Z52!#5Z:2!#5Z:2!#5Z:2!#5Z'7!~P82!#5Z'!sF<!#5Z%!sF<!#5Z%!sF<!#5Z%!sF<!#5Z82!#5Z:2!#5Z'!sx<!#5Z%!sF<!#5Z%!sF<!#5Z%!s8$!sC4!#5Z%!sC9!#5Z%!sC9!#5Z%!sC9!#5Z%!sC9!#5Z%!sC9!#5Z82!#5Z:2!#5Z:2!#5Z:2!#5Z:2!#5Z~!#5Z~!#5Z~!#5Z~!#5ZE!#;o$!#5LWAg01`Rf5f4O5Q2!z%%!#5L;!#R`31Q12f7!#5L$4!#Cd:4Q1FO2S25!#5354!#53:4!#53:4!#53'8!~%84!#53'!sF<!#53%!sF<!#53%!sF<!#53%!sF<!#5384!#53:4!#53'!sx<!#53%!sF<!#53%!sF<!#53%8O1!sC6!#53%!sC9!#53%!sC9!#53%!sC9!#53%!sC9!#53%!sC9!#5384!#53:4!#53:4!#53:4!#53:4!#53~!#53~!#53~!#53~!#537!#;:$!#4}WCg01aof6f5O5Q23!xN$!#4};!#`F31Q12f8!#4}$6!#Bn:6Q1HO2S27!#4d56!#4d:6!#4d'9!}Z86!#4d'!sF<!#4d%!sF<!#4d%!sF<!#4d%!sF<!#4d86!#4d:6!#4d'!sx<!#4d%!sF<!#4d%!sF<!#4d%9O1!sC6!#4d%!sC9!#4d%!sC9!#4d%!sC9!#4d%!sC9!#4d%!sC9!#4d86!#4d:6!#4d:6!#4d:6!#4d:6!#4d~!#4d~!#4d~!#4d~!#4d%!#:]$!#4VWEg01cOf7f6O5Q2!#4S$!#4V;!#m]31Q12f9!#4V$8!#Ax:8Q1JO2S29!#4=58!#4=':!}388!#4='!sF<!#4=%!sF<!#4=%!sF<!#4=%!sF<!#4=88!#4=:8!#4='!sx<!#4=%!sF<!#4=%!sF<!#4=%:O1!sC6!#4=%!sC9!#4=%!sC9!#4=%!sC9!#4=%!sC9!#4=%!sC9!#4=88!#4=:8!#4=:8!#4=:8!#4=:8!#4=~!#4=~!#4=~!#4=w!#:$$!#4/WGg01dof8f7O5Q27!x2$!#4/;!#zM31Q12f:!#4/$:!#A&::Q1LO2S2;Q1Mf;!|d8:!#3n'!sF<!#3n%!sF<!#3n%!sF<!#3n%!sF<!#3n8:!#3n::!#3n'!sx<!#3n%!sF<!#3n%!sF<!#3n%;O1!sC6!#3n%!sC9!#3n%!sC9!#3n%!sC9!#3n%!sC9!#3n%!sC9!#3n8:!#3n::!#3n::!#3n::!#3n::!#3n~!#3n~!#3n~!#3ni!#9K$!#3`WIg01fNf9f8O5Q29!w|$!#3`;!$-n31Q12f;!#3`$<!#@4'<!|:8<Q1OO2S2=Q1P!sI=!#3G%!sF<!#3G%!sF<!#3G%!sF<!#3G8<!#3G:<!#3G'!sx<!#3G%!sF<!#3G%!sF<!#3G%<O1!sC6!#3G%!sC9!#3G%!sC9!#3G%!sC9!#3G%!sC9!#3G%!sC9!#3G8<!#3G:<!#3G:<!#3G:<!#3G:<!#3G~!#3G~!#3G~!#3G[!#8n$!$,sRh0f:O1Q2;!wc$!#3-;Mf=!{T7!#35$<!#35$>!#?3'!sR82>!~j$S2?Q1R!sI=!~m&!sF<!~m&!sF<!~m9>!~m;>!~m+!sx<!~m&!sF<!~m&!sF<!~m&=O1!sC6!~m&!sC9!~m&!sC9!~m&!sC9!~m&!sC9!~m&!sC9!~m9>!~m;>!~m;>!~m;>!~m;>!~m~!~m~!~m~!~mQ!#8-$!~_SiNf<f;O2Q2=!wW$!~a<Pf>!~a==!~a%@!#>,'!sR82@!~>$S2AQ1T!sI=!~A&!sF<!~A9@!~A;@!~A+!sx<!~A&!sF<!~A&!sF<!~A&>O1!sC6!~A&!sC9!~A&!sC9!~A&!sC9!~A&!sC9!~A&!sC9!~A9@!~A;@!~A;@!~A;@!~A;@!~A~!~A~!~A~!~AC!#7L$!~3Sjnf=f<O2Q2!$D4$!~3<Rf?!~3=>!~3%B!#=''!sR82B!}h$S2CQ1V!sI=!}k9B!}k;B!}k+!sx<!}k&!sF<!}k&!sF<!}k&?O1!sC6!}k&!sC9!}k&!sC9!}k&!sC9!}k&!sC9!}k&!sC9!}k9B!}k;B!}k;B!}k;B!}k;B!}k~!}k~!}k~!}k5!#6h$!}]SlLf>f=O2Q2!$?v$!}]<Tf@!}]=?!}]%D!#<#'!sR82D!}:$S2E!}=6D!}=;D!}=+!s{<!}=&!sF<!}=&!sF<!}=&@!{\5D!}=+!sC9!}=&!sC9!}=&!sC9!}=&!sC9!}=&!sC9!}=9D!}=;D!}=;D!}=;D!}=;D!}=~!}=~!}=~!}/$?O!}/Vmjf?f>O2Q2!$;Y$!}/<VfA!}/=@!}/%F!#:{:F!|d$S2G!|g6F!|g+!t/82F!|g+!sF<!|g&!sF<!|g&A!{-5F!|g+!sC9!|g&!sC9!|g&!sC9!|g&!sC9!|g&!sC9!|g9F!|g;F!|g;F!|g;F!|g;F!|g~!|g~!|gt!#5H$!|YSoJf@f?O2Q2!$75$!|Y<!$mx3!|R$A!|R%H!#9w:H!|6$S2IQ1\fB!{Q8H!|9+!sF<!|9&!sF<!|9&B!zX5H!|9+!sC9!|9&!sC9!|9&!sC9!|9&!sC9!|9&!sC9!|99H!|9;H!|9;H!|9;H!|9;H!|9~!|9~!|9f!#4d$!|'R20!#?J$2!$2`$!|%<!$vb3!|%$B!|%%J!#8x'C!z}8J!{e$S2KQ1^!sI=!{h&!sF<!{h&C!z/5J!{h+!sC9!{h&!sC9!{h&!sC9!{h&!sC9!{h&!sC9!{h9J!{h;J!{h;J!{h;J!{h;J!{h~!{h~!{hX!#4,$!{ZS2I!|:$2!$-3$!{Z<\fD!#B8<C!{a%L!#8$'!sR82L!{>$S2MQ1`!sI=!{A&D!y`5L!{A+!sC9!{A&!sC9!{A&!sC9!{A&!sC9!{A&!sC9!{A9L!{A;L!{A;L!{A;L!{A;L!{A~!{A~!{AJ!#3P$!{3S3gfCfBO2Q2!$%`$!{5<^fE!{5=D!{5%N!#7,'!sR82N!zj$S2OQ1bfE!y45N!zm+!sC9!zm&!sC9!zm&!sC9!zm&!sC9!zm&!sC9!zm9N!zm;N!zm;N!zm;N!zm;N!zm~!zm~!zm<!~n%!z_S5FfDfCO2Q2M!z_A`fF!z_=E!z_%P!#6''F!x[5P!z<$S2QQ1d!sF:!z?&!sC9!z?&!sC9!z?&!sC9!z?&!sC9!z?9P!z?;P!z?;P!z?;P!z?;P!z?~!z?~!z?-!~2%!z1S6gfEfDO2Q2O!z1AbfG!wy4!z-%F!z-%R!#5#'!sO52R!yf$S2SQ1f!sF:!yi&!sC9!yi&!sC9!yi&!sC9!yi9R!yi;R!yi;R!yi;R!yi;R!yi~!yi{!}N%!y[S8IfFfEO2Q2Q!y[AdfHO!y[9G!y[%T!#3~'!sO52T!y;$S2UQ1h!sF:!y>&!sC9!y>&!sC9!y>9T!y>;T!y>;T!y>;T!y>;T!y>~!y>m!|m%!y0S9gfGfFO2Q2S!y0AffIO!y09H!y0%V!#3$'!sO52V!xh$S2WQ1j!sF:!xk&!sC9!xk9V!xk;V!xk;V!xk;V!xk;V!xk~!xk_!|4%!x]S;DfHfGO2Q2U!x]AhfJ!x]:I!x]%X!~&+!sO52X!x=$S2YQ1l!sF:!x@9X!x@;X!x@;X!x@;X!x@;X!x@~!x@Q!{S%!x2S<dfIfHO2Q2W!x2AjfK!x2:J!x2%Z!}++!sO52Z!wj$S2[!wm6Z!wm;Z!wm;Z!wm;Z!wm;Z!wm~!wmC!zr%!w_S>BfJfIO2Q2Y!w_AlfL!w_:K!w_%\!|-;\!w?$S2]!wB6\!wB;\!wB;\!wB;\!wB~!wB5!z<%!w4S?cfKfJO2Q2[!w4An!w08L!w0%^!{0;^!vl$S2_!vo6^!vo;^!vo;^!vo~!va$L!vaWAB!wA$2]!v_Ap!v_8M!v_%`!z4;`!vC$S2a!vF6`!vF;`!vFtfM!v8WB_!vp$2_!v8Ar!v88N!v8%b!y<;b!ut$S2c!uw6b!uwffN!uiWD>!vI$2a!uiAt!ui8O!ui%d!xF;d!uM$S2e!uPSfO!uBWE^!uz$2c!uBAv!uB8PO1O1!wMJfP!tmWG<!uM$2e!tmA!tK5fQ!t=WHYS2f!tx$!s,%i251bn01125!t#'pB2125!s:D1!s:D1!s:~!s:~!s:~!s:~!s:~!s:p!{G7Q14Q19f2O!#A?33!%yn%<!s?6!%yF83!%j>913!%yC:3!%yC:3!%yC:3!%yC:3!%yC:3!$qG'2!#g273!$eX'!sF<!$Z=%!sF<!$OP%!sF<!$E9%!sF<!%yC83!%yC:3!$%S'!sx<!#y8%!sF<!#qI%!sF<!#j0%!y,9!#cE%!sC9!#],%!sC9!#W@%!sC9!#Q~%!sC9!#M7%!sC9!#Hs713!#E&913!#Ab913!#>i913!#<?913!$2:~!$2:~!$2:c!s4~!s4~!s41f1O!#=^Pe!#6A'g02J6!|N$f1O3!skQi262HWpB0126i271w!s1$7i282iv!s2$8o").
Qed.

(* ======================================================================== *)
(** ** Part 2: the loop leaves for a reason (       's PHI: the fuel never runs out) *)
(* ======================================================================== *)

Section Loop.
  Variables (iv : ivariant) (NI NO WN TOT0 : Z).
  Hypothesis NI32 : 0 <= NI < 2 ^ 32.
  Hypothesis NO32 : 0 <= NO < 2 ^ 32.

  Lemma pinvc_HB : forall w, InflateInvC.pinvc NI NO WN TOT0 w -> HB w.
  Proof.
    intros [s c r] (_ & LR & _). apply InflateInv.LRNGq_R in LR. unfold InflateInv.RINV in LR. unfold HB. cbn [w_r]. lia.
  Qed.

  Lemma iterK_stuck : forall n w, InflateInvC.pinvc NI NO WN TOT0 w -> InflateInv.PHI w < Z.of_nat n ->
    match iterK_nat n (InflateGarb.gstep iv Z_NO_FLUSH) w with
    | inl _ => False
    | inr (SLeave, w') => stk w'
    | inr (SRet _, _) => True
    end.
  Proof.
    induction n as [|n IH]; intros w PI Hn.
    - exfalso. pose proof (InfcLoop.PHI_nonneg NI NO WN TOT0 w PI). lia.
    - rewrite (InflateGarb.iterK_gstep_S iv Z_NO_FLUSH).
      pose proof (InfcLoop.dispatch_okc iv Z_NO_FLUSH NI NO WN TOT0 NI32 NO32 w PI) as [_ A].
      pose proof (dispatch_stuck iv w (pinvc_HB w PI)) as R.
      destruct (dispatch iv Z_NO_FLUSH w) as [u w'|w'|rc w']; cbn [InflateInvC.apostc] in A.
      + destruct A as [P M]. apply IH; [exact P | lia].
      + exact R.
      + exact I.
  Qed.

  Theorem inf_loop_stuck : forall w, InflateInvC.pinvc NI NO WN TOT0 w ->
    let r := inf_loop iv Z_NO_FLUSH w in fst r = SLeave -> stk (snd r).
  Proof.
    intros w PI. cbv zeta. rewrite (InflateGarb.inf_loop_iter iv Z_NO_FLUSH).
    pose proof (iterK_stuck (Z.to_nat (InflateGarb.gfuel w)) w PI) as X.
    assert (F : InflateInv.PHI w < Z.of_nat (Z.to_nat (InflateGarb.gfuel w))).
    { unfold InflateGarb.gfuel. pose proof (InfcLoop.PHI_fuel NI NO WN TOT0 w PI).
      pose proof (InfcLoop.PHI_nonneg NI NO WN TOT0 w PI). rewrite Z2Nat.id; lia. }
    specialize (X F). destruct (iterK_nat _ _ w) as [w'|[[|rc] w']]; [exfalso; exact X | intros _; exact X | discriminate].
  Qed.
End Loop.

(* ======================================================================== *)
(** ** Part 3: inflate_p *)
(* ======================================================================== *)

(** the leave's result: its code, the input consumed, the output written *)
Lemma leave_tail_fields : forall flush s c r, let z := snd (HarnessFacts.leave_tail flush s c r) in
  zr_rc z = (if (((wrap32 (ir_in r - ic_avail_in c) =? 0) && (wrap32 (ir_out r - ic_avail_out c) =? 0))
                 || (flush =? Z_FINISH)) && (ir_ret r =? Z_OK) then Z_BUF_ERROR else ir_ret r)
  /\ zr_consumed z = ic_next_in c /\ zr_output z = arr_slice (ic_outbuf c) 0 (ic_next_out c).
Proof.
  intros flush s c r. unfold HarnessFacts.leave_tail. cbv zeta.
  match goal with |- context [if ?b then _ else (?s1, ?c1)] => destruct b end; cbn; repeat split.
Qed.

(** the loop's exit, on the call's own record: its registers satisfy RINV over the unpadded input, and a leave was for a
    reason (InfcCall.entryc on the head-erased padded entry, InflatePad / InflatePHead to come back) *)
Lemma exit_facts : forall iv s zc,
  InflateInvC.UIc (iset_head s 0) -> InflateInvCall.zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
  InflateInvW.WCL s ->
  let r := inf_loop iv Z_NO_FLUSH (InflateHmBridge.went s zc) in
  (fst r = SLeave -> stk (snd r))
  /\ 0 <= ir_have (w_r (snd r))
  /\ ir_next (w_r (snd r)) + ir_have (w_r (snd r)) = zlength (zc_input zc)
  /\ 0 <= ir_put (w_r (snd r)) /\ 0 <= ir_left (w_r (snd r)) /\ ir_put (w_r (snd r)) + ir_left (w_r (snd r)) = zc_avail_out zc
  /\ ir_in (w_r (snd r)) = zlength (zc_input zc)
  /\ ir_left (w_r (snd r)) <= ir_out (w_r (snd r)) <= zc_avail_out zc
  /\ ir_out (w_r (snd r)) - ir_left (w_r (snd r)) <= ir_put (w_r (snd r)).
Proof.
  intros iv s zc U ZC N4 WC. cbv zeta.
  pose proof (InflateInvCall.zcall_NI zc ZC) as HNI. pose proof (InflateInvCall.zcall_NO zc ZC) as HNO.
  assert (HNI4 : 0 <= zlength (zc_input zc) + 4 < 2 ^ 32) by lia.
  pose proof (InfcCall.entryc (iset_head s 0) zc U ZC N4 WC) as PI.
  pose proof (InfcLoop.inf_loop_exit iv Z_NO_FLUSH _ _ _ _ HNI4 HNO _ PI) as X.
  pose proof (inf_loop_stuck iv _ _ _ _ HNI4 HNO _ PI) as Y.
  (* zlib 1.4 (            ,           ): the padded run ends at the plain world with SOME total_in t (rt14's
     inf_loop_pad_ex: 1.4's DICT arm moves total_in); these facts read only the state and the registers *)
  destruct (InflatePad.inf_loop_pad_ex iv Z_NO_FLUSH (InflateInvApi.W1M (iset_head s 0) (icall_of_zcall zc)))
    as (t & EP & _).
  rewrite EP in X, Y. cbv zeta in X, Y. cbn [fst snd] in X, Y.
  change (InflateInvApi.W1M (iset_head s 0) (icall_of_zcall zc))
    with (InflatePHead.wentry (InflatePHead.sent (iset_head s 0)) (icall_of_zcall zc)) in X, Y.
  rewrite InflatePHead.inf_loop_entry_head in X, Y. cbn [fst snd] in X, Y.
  change (InflatePHead.wentry (InflatePHead.sent s) (icall_of_zcall zc)) with (InflateHmBridge.went s zc) in X, Y.
  destruct (inf_loop iv Z_NO_FLUSH (InflateHmBridge.went s zc)) as [stop [s' c' r']].
  cbn [fst snd w_r w_s w_c] in X, Y |- *.
  unfold InflatePHead.whd in X, Y. cbn [w_s w_c w_r] in X, Y. rewrite !InflatePad.tin_set_eq in X, Y.
  rewrite InflatePad.wpad_eq in X, Y. cbn [w_s w_c w_r] in X, Y.
  destruct X as (LR & _). apply InflateInv.LRNGq_iff in LR. destruct LR as (_ & _ & RI & _).
  unfold InflateInv.RINV in RI. cbn [InflatePad.padr ir_next ir_have ir_put ir_left ir_in ir_out irset_in irset_next] in RI.
  split.
  - intros E. specialize (Y E). unfold stk in Y |- *. cbn in Y |- *. exact Y.
  - lia.
Qed.

(** the loop's direct returns are never Z_OK (InfcLoop.inf_loop_rcc on the head-erased padded entry) *)
Lemma exit_ret : forall iv s zc,
  InflateInvC.UIc (iset_head s 0) -> InflateInvCall.zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
  InflateInvW.WCL s ->
  forall rc, fst (inf_loop iv Z_NO_FLUSH (InflateHmBridge.went s zc)) = SRet rc -> rc <> Z_OK.
Proof.
  intros iv s zc U ZC N4 WC rc E.
  pose proof (InflateInvCall.zcall_NI zc ZC) as HNI. pose proof (InflateInvCall.zcall_NO zc ZC) as HNO.
  assert (HNI4 : 0 <= zlength (zc_input zc) + 4 < 2 ^ 32) by lia.
  pose proof (InfcCall.entryc (iset_head s 0) zc U ZC N4 WC) as PI.
  assert (RB0 : InflateRc.RB (InflateInvC.wpad (InflateInvApi.W1M (iset_head s 0) (icall_of_zcall zc)))).
  { left. reflexivity. }
  pose proof (InfcLoop.inf_loop_rcc iv Z_NO_FLUSH _ _ _ _ HNI4 HNO _ PI RB0) as X.
  (* zlib 1.4 (            ,           ): rt14's inf_loop_pad_ex (the code is the plain run's either way) *)
  destruct (InflatePad.inf_loop_pad_ex iv Z_NO_FLUSH (InflateInvApi.W1M (iset_head s 0) (icall_of_zcall zc)))
    as (t & EP & _).
  rewrite EP in X. cbv zeta in X. cbn [fst snd] in X.
  change (InflateInvApi.W1M (iset_head s 0) (icall_of_zcall zc))
    with (InflatePHead.wentry (InflatePHead.sent (iset_head s 0)) (icall_of_zcall zc)) in X.
  rewrite InflatePHead.inf_loop_entry_head in X. cbn [fst snd] in X.
  change (InflatePHead.wentry (InflatePHead.sent s) (icall_of_zcall zc)) with (InflateHmBridge.went s zc) in X.
  rewrite E in X. unfold InflateRc.RR in X. intros ->. unfold Z_OK, Z_NEED_DICT, Z_MEM_ERROR, Z_STREAM_ERROR in X. lia.
Qed.

(** STUCK on inflate_p: a Z_OK result used all its input or all its output room *)
Theorem inflate_p_stuck : forall iv ans s zc,
  InflateInvC.UIc (iset_head s 0) -> InflateInvCall.zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
  InflateInvW.WCL s ->
  let z := snd (fst (HarnessFacts.inflate_p iv ans s zc Z_NO_FLUSH)) in
  zr_rc z = Z_OK ->
  zr_consumed z = zlength (zc_input zc) \/ zlength (zr_output z) = zc_avail_out zc.
Proof.
  intros iv ans s zc U ZC N4 WC. cbv zeta.
  destruct (inflateStateCheck s) eqn:Hc.
  - unfold HarnessFacts.inflate_p. rewrite Hc. cbn. intros E. discriminate E.
  - pose proof (exit_facts iv s zc U ZC N4 WC) as X. cbv zeta in X.
    pose proof (exit_ret iv s zc U ZC N4 WC) as XR.
    rewrite (InflateHmBridge.inflate_p_went iv ans s zc Z_NO_FLUSH Hc).
    destruct (inf_loop iv Z_NO_FLUSH (InflateHmBridge.went s zc)) as [stop [s' c' r']].
    cbn [fst snd w_r] in X, XR.
    destruct X as (STK & H0 & NH & P0 & L0 & PL & IN & LO & OL).
    destruct stop as [|rc]; cbn [fst snd].
    + specialize (STK eq_refl). unfold stk in STK. cbn [w_r] in STK.
      unfold HarnessFacts.inf_leave_p. cbv zeta.
      match goal with |- context [let '(so, asked) := ?e in _] => destruct e as [[s''|] asked] end.
      * cbn [fst]. pose proof (leave_tail_fields Z_NO_FLUSH s'' (w_c (RESTORE (mkW s' c' r'))) (w_r (RESTORE (mkW s' c' r'))))
          as (RC & CO & OU).
        cbv zeta in RC, CO, OU. rewrite RC, CO, OU. cbn [RESTORE w_c w_r w_s icset_next_out icset_avail_out icset_next_in
          icset_avail_in ic_next_in ic_next_out ic_outbuf ic_avail_in ic_avail_out iset_hold iset_bits].
        destruct (Z.eqb_spec (ir_ret r') Z_OK) as [R0|R0].
        { intros _. destruct (STK R0) as [HZ|LZ]; [left; lia| right; rewrite arr_slice_length; lia]. }
        { rewrite Bool.andb_false_r. intros E. contradiction. }
      * cbn. intros E. discriminate E.
    + intros E. exact (False_ind _ (XR rc eq_refl E)).
Qed.

(** PROGRESS on inflate_p, from InflateCall.inflate_p_post's IPOST (under UI) *)
Theorem inflate_p_progress : forall iv ans s zc,
  InflateInvCall.UI s -> InflateInvCall.zcall_ok zc -> InflateInvW.WCL s ->
  let z := snd (fst (HarnessFacts.inflate_p iv ans s zc Z_NO_FLUSH)) in
  zr_rc z = Z_OK -> 0 < zr_consumed z \/ zr_output z <> nil.
Proof.
  intros iv ans s zc U ZC WC. cbv zeta.
  pose proof (InflateCall.inflate_p_post iv ans s zc Z_NO_FLUSH U ZC WC) as P.
  destruct (HarnessFacts.inflate_p iv ans s zc Z_NO_FLUSH) as [p asked]. destruct P as [_ IP].
  unfold InflateCall.IPOST in IP. destruct IP as (_ & _ & _ & _ & _ & PG). cbn [fst].
  intros E. destruct (PG E) as [C|O]; [left; exact C| right].
  destruct (zr_output (snd p)) as [|b l]; [unfold zlength in O; cbn in O; lia| discriminate].
Qed.

(* ======================================================================== *)
(** ** Part 4: inflate_hm, under any hooks (InflateHmBridge: the plain ZRet, or the denied grant's Z_MEM_ERROR) *)
(* ======================================================================== *)

(** a Z_OK result of inflate_hm is inflate_p's, for the hooks' window answer *)
Lemma hm_ok_as_p : forall {St} (hooks : zhooks St) s zc hd st x st',
  InflateInvCall.zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 -> InflateCarDef.CAR s ->
  InflateHead.inflate_hm ivar_16 hooks s zc Z_NO_FLUSH hd st = MRet (x, st') ->
  zr_rc (snd (fst x)) = Z_OK ->
  exists ans, snd (fst x) = snd (fst (HarnessFacts.inflate_p ivar_16 ans s zc Z_NO_FLUSH)).
Proof.
  intros St hooks s zc hd st x st' ZC N4 C H E.
  destruct C as (Uc & WC & _).
  destruct (InflateHmBridge.inflate_hm_bridge ivar_16 hooks s zc Z_NO_FLUSH hd st x st' Uc ZC N4 WC H) as [ans [B| Dn]].
  - exists ans. destruct B as (_ & _ & _ & B4). exact B4.
  - exfalso. destruct Dn as (wh & wp & _ & _ & _ & EX & _). rewrite EX in E. cbn in E. discriminate E.
Qed.

(** INF_STUCK's STUCK conjunct: needs CAR only *)
Theorem inflate_hm_stuck0 : forall {St} (hooks : zhooks St) s zc hd st x st',
  InflateInvCall.zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 -> InflateCarDef.CAR s ->
  InflateHead.inflate_hm ivar_16 hooks s zc Z_NO_FLUSH hd st = MRet (x, st') ->
  zr_rc (snd (fst x)) = Z_OK ->
  zr_consumed (snd (fst x)) = zlength (zc_input zc) \/ zlength (zr_output (snd (fst x))) = zc_avail_out zc.
Proof.
  intros St hooks s zc hd st x st' ZC N4 C H E.
  destruct (hm_ok_as_p hooks s zc hd st x st' ZC N4 C H E) as [ans EQ]. rewrite EQ in E |- *.
  destruct C as (Uc & WC & _). exact (inflate_p_stuck ivar_16 ans s zc Uc ZC N4 WC E).
Qed.

(** INF_STUCK with UI_INFLATE's premise: both conjuncts *)
Theorem inflate_hm_stuck : forall {St} (hooks : zhooks St) s zc hd st x st',
  InflateInvCall.zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 -> InflateCarDef.CAR s -> InflateInvCall.UI s ->
  InflateHead.inflate_hm ivar_16 hooks s zc Z_NO_FLUSH hd st = MRet (x, st') ->
  zr_rc (snd (fst x)) = Z_OK ->
  (zr_consumed (snd (fst x)) = zlength (zc_input zc) \/ zlength (zr_output (snd (fst x))) = zc_avail_out zc)
  /\ (0 < zr_consumed (snd (fst x)) \/ zr_output (snd (fst x)) <> nil).
Proof.
  intros St hooks s zc hd st x st' ZC N4 C U H E.
  split; [exact (inflate_hm_stuck0 hooks s zc hd st x st' ZC N4 C H E)|].
  destruct (hm_ok_as_p hooks s zc hd st x st' ZC N4 C H E) as [ans EQ]. rewrite EQ in E |- *.
  destruct C as (_ & WC & _). exact (inflate_p_progress ivar_16 ans s zc U ZC WC E).
Qed.


