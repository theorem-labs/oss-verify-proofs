(*            (shared C5               , rules               ):                                ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                      (                      ;                 /       ): r2 ASan edition. retarget_r5 (         , ASan
   AddrA pair): no literal to relabel; namecheck / decscan clean. Nothing changed but the module paths (and one word of
   the 11-15 comment below, which the release's forbidden-word grep matched). *)
(*           SPEED EDITION (   , proof only, statements unchanged): the shadow-window range closers name each quotient
   once with its bounds (dq_lia, two small lemmas) instead of Z.div_mod_to_equations; the old `2,4:` sentences are one
   sentence per goal; side conditions run over their own facts. *)
(* pc-inflate (ASan arm 22's inflateSync,           ): the closing of A_isyncStmt.isync_postA shared by the call's three
   exits (Z_BUF_ERROR, Z_DATA_ERROR, Z_OK). Between the entry's post (A_isyncEntA.isync_ent_postA, at mE) and the
   return (at mX) the blocks write only the ranges [safeA] allows: the stream (z_stream, state), the stack between
   __asan_memset's window and sp, that window's shadow, the fake frame F, its shadow, the slot flag. Then:
   - the frame rule (client_keepA): every client address of the caller's heap list at sp off the stream is kept: the
     stack window's shadow is zero at both ends, the rest is untouched by the entry (agree_out / fk_keep) and outside
     every later range;
   - the stack's shadow window under sp zero again (szX_closeA);
   - post_closeA: isync_postA from those, the heap and the representation at mX given by the exit's caller. NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface InflateState InflateSync InflateCarDef InflateCarReq.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require EntryKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_isyncStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_isyncKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_isyncEntA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_updwinF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_irwStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock.
Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation FKB0 F := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                            (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake 0) F
                            (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 0)).
Local Notation fflag := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fflag.

(** the ranges the blocks after the entry may write *)
Definition safeA (pv S SP SB F fl : Z) (iv : Z * Z) : Prop :=
  (pv <= fst iv /\ snd iv <= pv + 112) \/ (S <= fst iv /\ snd iv <= S + 7176) \/ (SB - 4096 <= fst iv /\ snd iv <= SP)
  \/ (shadow_of (SB - 4096) <= fst iv /\ snd iv <= shadow_of SB) \/ (F <= fst iv /\ snd iv <= F + 64)
  \/ (shadow_of F <= fst iv /\ snd iv <= shadow_of F + 8) \/ (fl <= fst iv /\ snd iv <= fl + 1).

Lemma outside_safeA : forall (G : Z * Z -> Prop) W x, Forall G W ->
  (forall iv, G iv -> ~ (fst iv <= x < snd iv)) -> outside W x.
Proof.
  intros G W x FW H. induction FW as [|[l h] W' Hlh FW' IH]; cbn [outside]; [exact I|].
  split; [exact (H (l, h) Hlh)| exact IH].
Qed.

(** a shadow address as a quotient *)
Lemma shadow_divI : forall a, 0 <= a -> shadow_of a = a / 8 + 2147450880.
Proof. intros a Ha. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. reflexivity. Qed.
Lemma shad_divI : forall a, 0 <= a -> AsanEmbed.shad a = a / 8 + 2147450880.
Proof. intros a Ha. unfold AsanEmbed.shad, AsanEmbed.ASHOFF. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. lia. Qed.

(**               (speed edition, proof only): a quotient by a positive numeral between its two bounds, and an
    alignment fact as a product. [dq_lia] names each quotient once with its bounds and turns each [v mod m = 0] into
    [v = m * q], so lia sees linear facts only (no Z.div_mod_to_equations case splits). *)
Lemma divb_isyncI : forall v m, 0 < m -> m * (v / m) <= v < m * (v / m) + m.
Proof.
  intros v m Hm. pose proof (Z.div_mod v m ltac:(lia)) as E. pose proof (Z.mod_pos_bound v m Hm) as B. lia.
Qed.
Lemma mod0_isyncI : forall v m, 0 < m -> v mod m = 0 -> v = m * (v / m).
Proof. intros v m Hm H. pose proof (Z.div_mod v m ltac:(lia)) as E. lia. Qed.

Local Ltac dq_lia :=
  repeat match goal with H : ?v mod ?m = 0 |- _ => apply (mod0_isyncI v m eq_refl) in H end;
  repeat match goal with
         | H : context [?v / ?m] |- _ =>
             let q := fresh "q" in pose proof (divb_isyncI v m eq_refl); set (q := v / m) in *; clearbody q
         | |- context [?v / ?m] =>
             let q := fresh "q" in pose proof (divb_isyncI v m eq_refl); set (q := v / m) in *; clearbody q
         end;
  lia.

(** a zero-shadowed range's shadow byte, as the memory holds it *)
Lemma shz0_byteI : forall (m : mem) P len x, shz0 psegs m P len -> 0 <= P -> P mod 8 = 0 -> len mod 8 = 0 ->
  shadow_of P <= x < shadow_of P + len / 8 -> m (wa x) = Some (Z_to_bv 8 0).
Proof.
  intros m P len x H P0 P8 L8 Hx. unfold shz0, u8ro in H. destruct H as (_ & B1 & B).
  rewrite shadow_divI in Hx by lia.
  assert (EN : nshz P len = Z.to_nat (len / 8)).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by (Z.div_mod_to_equations; lia). change (2 ^ 3) with 8.
    destruct (Z_le_gt_dec len 0) as [L0|L0].
    - assert (len / 8 <= 0) by (Z.div_mod_to_equations; lia). lia.
    - f_equal. Z.div_mod_to_equations. lia. }
  rewrite repeat_length, EN, shadow_divI in B1 by lia.
  assert (XT : x < 2 ^ 64) by (destruct (Z_le_gt_dec len 0); [lia| rewrite Z2Nat.id in B1 by (Z.div_mod_to_equations; lia); lia]).
  specialize (B (Z.to_nat (x - shadow_of P))). rewrite repeat_length, EN in B.
  rewrite shadow_divI in B by lia. rewrite Z2Nat.id in B by lia.
  replace (P / 8 + 2147450880 + (x - (P / 8 + 2147450880))) with x in B by lia.
  rewrite nth_error_repeat in B by lia. rewrite ref_mrd_overlay in B.
  - apply B. lia.
  - assert (0 <= P / 8) by (apply Z.div_pos; lia).
    rewrite wa_unsigned by lia. right. lia.
Qed.

Section CloseA.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Hypothesis FFA : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.FrameFlagA.fake_flag_a AI.

  (** every block of the heap list lies in client memory (heap blocks by AI_block, fake frames inside the fake region
      by the flag law), the entry's lb_ablk *)
  Lemma lb_ablkI : forall L RNG st LB0 (m : mem), AHEAPa L RNG st LB0 m ->
    ABase.ablk (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ) -> EntryKitA.lb_ablk LB0.
  Proof.
    intros L RNG st LB0 m HA FKA b Hb. destruct b as [[p | c] A n].
    - pose proof (AMalloc_iface.AI_block AI L RNG st _ m p A n HA Hb) as (_ & (AB1 & _) & _). exact AB1.
    - pose proof (FFA L RNG st _ m c A n HA Hb) as (_ & _ & _ & _ & _ & _ & _ & F1 & F2).
      cbn [ABase.ab_addr ABase.ab_size]. eapply ABase.ablk_sub; [exact FKA | lia | lia].
  Qed.

  (** the fresh frame apart from every other block of the list *)
  Lemma frame_apartA : forall L RNG st LB0 (M : mem) F, AHEAPa L RNG st (FKB0 F :: LB0) M ->
    forall b, In b LB0 -> ABase.ab_addr b + ABase.ab_size b <= F \/ F + 64 <= ABase.ab_addr b.
  Proof.
    intros L RNG st LB0 M F HA b Hb.
    pose proof (AMalloc_iface.AI_blocks_nodup AI L RNG st _ M HA) as ND.
    assert (NE : FKB0 F <> b) by (intros E; subst b; inversion ND; contradiction).
    pose proof (AMalloc_iface.AI_blocks_disjoint AI L RNG st _ M _ _ HA (or_introl eq_refl) (or_intror Hb) NE) as DJ.
    cbn [ABase.ab_addr ABase.ab_size] in DJ. unfold AFake_iface.fk_fsize in DJ. change (2 ^ (6 + 0)) with 64 in DJ. lia.
  Qed.

  (** the facts every range argument below uses: the blocks of the list (app memory below ATOP, apart from F and the
      flag), the client image ranges (below the image's end), the flag (app memory below ATOP) *)
  Definition placeA (L : ABase.alayout) (LB0 : list ablock) (F fl : Z) : Prop :=
    (forall b, In b LB0 -> ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b) /\ 0 <= ABase.ab_size b
       /\ (ABase.ab_addr b + ABase.ab_size b <= F \/ F + 64 <= ABase.ab_addr b)
       /\ (fl + 1 <= ABase.ab_addr b \/ ABase.ab_addr b + ABase.ab_size b <= fl))
    /\ (forall iv, In iv CI -> 0 <= fst iv /\ snd iv <= ABase.AIMG_HI)
    /\ ABase.ablk fl (fl + 1) /\ ~ ABase.in_ranges CI fl.

  Lemma placeAI : forall L RNG st LB0 (M : mem) F, AHEAPa L RNG st (FKB0 F :: LB0) M ->
    ABase.ablk (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ) -> placeA L LB0 F (fflag L 0 F).
  Proof.
    intros L RNG st LB0 M F HA FKA.
    pose proof (FFA L RNG st _ M 0 F (AFake_iface.fk_fsize 0) HA (or_introl eq_refl))
      as (_ & _ & FLB & _ & FLD & FLCI & _ & _ & _).
    split; [| split; [| split; [exact FLB| exact FLCI]]].
    - intros b Hb. split; [exact (lb_ablkI L RNG st _ M HA FKA b (or_intror Hb))|].
      pose proof (AMalloc_iface.AI_block_bounds AI L RNG st _ M b HA (or_intror Hb)) as (_ & B2 & _).
      split; [exact B2|]. split; [exact (frame_apartA L RNG st LB0 M F HA b Hb)| exact (FLD b (or_intror Hb))].
    - intros iv Hiv. split; [exact (AMalloc_iface.AI_aci_lo AI iv Hiv)| exact (AMalloc_iface.AI_aci_img AI iv Hiv)].
  Qed.

  (** the frame rule *)
  Lemma client_keepA : forall L (LB0 : list ablock) (m mE mX : mem) (SP lo SB F pv S : Z) (P : Z -> Prop) Wall,
    placeA L LB0 F (fflag L 0 F) ->
    ATOP + 4096 <= lo -> HIGHMEM_LO <= lo -> lo + 4352 <= SP -> SP <= 2 ^ 47 -> SP mod 16 = 0 ->
    (SB = SP - 224 \/ SB = SP - 240) -> 0 < F -> F mod 64 = 0 -> ABase.ablk F (F + 64) ->
    ABase.al_fake L <= F -> ABase.AIMG_HI <= ABase.al_fake L ->
    ABase.al_fake L + AFake_iface.FAKESZ <= ATOP ->
    ABase.ablk (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ) ->
    FrameA.fk_keep LB0 m mE ->
    MemRel.agree_out (FrameA.fake_out L ++ stk_out SB 4096 ++ [(SP - 256, 256)]) m mE ->
    munch Wall mE mX -> Forall (safeA pv S SP SB F (fflag L 0 F)) Wall ->
    stk_shz0 psegs m SP 4352 -> stk_shz0 psegs mX SB 4096 ->
    (forall x, pv <= x < pv + 112 -> P x) -> (forall x, S <= x < S + 7176 -> P x) ->
    forall a, 0 <= a < 2 ^ 64 -> AMalloc_iface.aclient_addr CI LB0 SP a -> ~ P a -> mX (wa a) = m (wa a).
  Proof.
    intros L LB0 m mE mX SP lo SB F pv S P Wall (BB & CB & FLB & FLCI) LOA LOH LOS SPH SP16 SBc FP F64 ABK FIN1 AF1 AF2
      FKB FKE AGE MUX SAFE SZ0 SZX PPV PS a Ha CA NP.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    set (fl := fflag L 0 F) in *.
    unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS, HIGHMEM_LO in *. unfold AFake_iface.FAKESZ in AF2, FKB.
    assert (SB32 : SB mod 32 = 0 \/ True) by (right; exact I).
    destruct (Z_le_gt_dec (shadow_of (SB - 4096)) a) as [W1|W1];
      [destruct (Z_lt_le_dec a (shadow_of SB)) as [W2|W2]|].
    1: { (* the stack window's shadow: zero at both ends *)
      rewrite (shz0_byteI mX (SB - 4096) 4096 a SZX); [| lia| clear - SBc SP16; Z.div_mod_to_equations; lia| reflexivity|].
      2: { rewrite !shadow_divI in * by lia. split; [lia|]. clear - W2 SBc LOS LOA AL. Z.div_mod_to_equations. lia. }
      rewrite (shz0_byteI m (SP - 4352) 4352 a SZ0); [reflexivity| lia| clear - SP16; Z.div_mod_to_equations; lia| reflexivity|].
      rewrite !shadow_divI in * by lia. clear - W1 W2 SBc SP16 LOS LOA AL. Z.div_mod_to_equations. lia. }
    all: assert (NW : ~ (shadow_of (SB - 4096) <= a < shadow_of SB)) by lia.
    all: clear W1; try clear W2.
    all: rewrite !shadow_divI in NW by lia.
    all: rewrite (MUX (wa a)).
    (*     (speed edition): the old `2,4:` sentence split: per goal (the second goal is number 3 once the first
       closes), the client address case split in one sentence, then one sentence per case (each new case goal
       is number 2, resp. 3, in turn); each written range by its own short fact list (the old list as a
       fallback); the quotients by dq_lia *)
    2: (rewrite wa_unsigned by (clear - Ha; lia); apply (outside_safeA _ Wall a SAFE); intros [l h] SF Hin; cbn [fst snd] in Hin;
        unfold safeA in SF; cbn [fst snd] in SF; rewrite !shadow_divI in SF by (clear - LOS LOA AL SBc FP; lia);
        destruct SF as [SF|[SF|SF]];
        [ apply NP, PPV; clear - SF Hin; lia | apply NP, PS; clear - SF Hin; lia |];
        unfold AMalloc_iface.aclient_addr, ABase.in_ranges, ABase.in_block, ABase.in_fake in CA;
        destruct CA as [CA|[(iv & Hiv & CA)|[(b & Hb & CA)|(a' & [CA|[(iv & Hiv & CA)|(c & A & n & Hb & CA)]] & ->)]]]).
    2: (destruct SF as [SF|[SF|[SF|[SF|SF]]]];
        [ first [solve [clear - CA SF Hin; lia]| clear - CA SF Hin SPH LOS LOA AL AH F64 FP ABK AF1 AF2 FIN1 FLB SBc; dq_lia]
        | first [solve [clear - CA SF Hin SBc LOS LOA AL; dq_lia]| clear - CA SF Hin SPH LOS LOA AL AH F64 FP ABK AF1 AF2 FIN1 FLB SBc; dq_lia]
        | first [solve [clear - CA SF Hin ABK LOS LOA AL; lia]| clear - CA SF Hin SPH LOS LOA AL AH F64 FP ABK AF1 AF2 FIN1 FLB SBc; dq_lia]
        | first [solve [clear - CA SF Hin ABK AL AH LOS LOA; dq_lia]| clear - CA SF Hin SPH LOS LOA AL AH F64 FP ABK AF1 AF2 FIN1 FLB SBc; dq_lia]
        | first [solve [clear - CA SF Hin FLB LOS LOA AL; lia]| clear - CA SF Hin SPH LOS LOA AL AH F64 FP ABK AF1 AF2 FIN1 FLB SBc; dq_lia] ]).
    2: (pose proof (CB iv Hiv) as CBi; destruct SF as [SF|[SF|[SF|[SF|SF]]]];
        [ first [solve [clear - CA CBi SF Hin SBc LOS LOA AL; lia]| clear - CA CBi SF Hin SPH LOS LOA AL AH F64 FP ABK AF1 AF2 FIN1 FLB SBc; dq_lia]
        | first [solve [clear - CA CBi SF Hin SBc LOS LOA AL; dq_lia]| clear - CA CBi SF Hin SPH LOS LOA AL AH F64 FP ABK AF1 AF2 FIN1 FLB SBc; dq_lia]
        | first [solve [clear - CA CBi SF Hin ABK; lia]| clear - CA CBi SF Hin SPH LOS LOA AL AH F64 FP ABK AF1 AF2 FIN1 FLB SBc; dq_lia]
        | first [solve [clear - CA CBi SF Hin FP; dq_lia]| clear - CA CBi SF Hin SPH LOS LOA AL AH F64 FP ABK AF1 AF2 FIN1 FLB SBc; dq_lia]
        | apply FLCI; exists iv; split; [exact Hiv| clear - CA SF Hin; lia] ]).
    2: (pose proof (BB b Hb) as (Bk & Bs & BF & Bfl); destruct SF as [SF|[SF|[SF|[SF|SF]]]];
        [ first [solve [clear - CA Bk SF Hin SBc LOS LOA AL; lia]| clear - CA Bk Bs BF Bfl SF Hin SPH LOS LOA AL AH F64 FP ABK SBc; dq_lia]
        | first [solve [clear - CA Bk SF Hin SBc SPH LOS LOA AL; dq_lia]| clear - CA Bk Bs BF Bfl SF Hin SPH LOS LOA AL AH F64 FP ABK SBc; dq_lia]
        | first [solve [clear - CA BF SF Hin; lia]| clear - CA Bk Bs BF Bfl SF Hin SPH LOS LOA AL AH F64 FP ABK SBc; dq_lia]
        | first [solve [clear - CA Bk SF Hin ABK FP AL AH; dq_lia]| clear - CA Bk Bs BF Bfl SF Hin SPH LOS LOA AL AH F64 FP ABK SBc; dq_lia]
        | first [solve [clear - CA Bfl SF Hin; lia]| clear - CA Bk Bs BF Bfl SF Hin SPH LOS LOA AL AH F64 FP ABK SBc; dq_lia] ]).
    2: (rewrite shad_divI in Hin, NW by (clear - CA AL; lia); destruct SF as [SF|[SF|[SF|[SF|SF]]]];
        [ first [solve [clear - CA SF Hin SBc LOS LOA AL; dq_lia]| clear - CA SF Hin SPH LOS LOA AL AH F64 FP ABK AF1 AF2 FIN1 FLB SBc NW; dq_lia]
        | first [solve [clear - SF Hin NW; lia]| clear - CA SF Hin SPH LOS LOA AL AH F64 FP ABK AF1 AF2 FIN1 FLB SBc NW; dq_lia]
        | first [solve [clear - CA SF Hin ABK AL; dq_lia]| clear - CA SF Hin SPH LOS LOA AL AH F64 FP ABK AF1 AF2 FIN1 FLB SBc NW; dq_lia]
        | first [solve [clear - CA SF Hin ABK AL; dq_lia]| clear - CA SF Hin SPH LOS LOA AL AH F64 FP ABK AF1 AF2 FIN1 FLB SBc NW; dq_lia]
        | first [solve [clear - CA SF Hin FLB AL; dq_lia]| clear - CA SF Hin SPH LOS LOA AL AH F64 FP ABK AF1 AF2 FIN1 FLB SBc NW; dq_lia] ]).
    2: (pose proof (CB iv Hiv) as CBi; rewrite shad_divI in Hin by (clear - CA CBi; lia); destruct SF as [SF|[SF|[SF|[SF|SF]]]];
        [ first [solve [clear - CA CBi SF Hin SBc LOS LOA AL; dq_lia]| clear - CA CBi SF Hin SPH LOS LOA AL AH F64 FP ABK AF1 AF2 FIN1 FLB SBc NW; dq_lia]
        | first [solve [clear - CA CBi SF Hin SBc LOS LOA AL; dq_lia]| clear - CA CBi SF Hin SPH LOS LOA AL AH F64 FP ABK AF1 AF2 FIN1 FLB SBc NW; dq_lia]
        | first [solve [clear - CA CBi SF Hin ABK; dq_lia]| clear - CA CBi SF Hin SPH LOS LOA AL AH F64 FP ABK AF1 AF2 FIN1 FLB SBc NW; dq_lia]
        | first [solve [clear - CA CBi SF Hin ABK F64; dq_lia]| clear - CA CBi SF Hin SPH LOS LOA AL AH F64 FP ABK AF1 AF2 FIN1 FLB SBc NW; dq_lia]
        | first [solve [clear - CA CBi SF Hin FLB; dq_lia]| clear - CA CBi SF Hin SPH LOS LOA AL AH F64 FP ABK AF1 AF2 FIN1 FLB SBc NW; dq_lia] ]).
    2: (pose proof (BB _ Hb) as (Bk & Bs & BF & Bfl); cbn [ABase.ab_addr ABase.ab_size] in Bk, Bs, BF, Bfl;
        rewrite shad_divI in Hin by (clear - CA Bk; lia); destruct SF as [SF|[SF|[SF|[SF|SF]]]];
        [ first [solve [clear - CA Bk SF Hin SBc LOS LOA AL AH; dq_lia]| clear - CA Bk Bs BF SF Hin SPH LOS LOA AL AH F64 FP ABK FLB SBc NW; dq_lia]
        | first [solve [clear - CA Bk SF Hin SBc LOS LOA AL; dq_lia]| clear - CA Bk Bs BF SF Hin SPH LOS LOA AL AH F64 FP ABK FLB SBc NW; dq_lia]
        | first [solve [clear - CA Bk SF Hin ABK AL AH; dq_lia]| clear - CA Bk Bs BF SF Hin SPH LOS LOA AL AH F64 FP ABK FLB SBc NW; dq_lia]
        | first [solve [clear - CA BF SF Hin F64; dq_lia]| clear - CA Bk Bs BF SF Hin SPH LOS LOA AL AH F64 FP ABK FLB SBc NW; dq_lia]
        | first [solve [clear - CA Bk SF Hin FLB AL AH; dq_lia]| clear - CA Bk Bs BF SF Hin SPH LOS LOA AL AH F64 FP ABK FLB SBc NW; dq_lia] ]).
    3: (rewrite wa_unsigned by (clear - Ha; lia); apply (outside_safeA _ Wall a SAFE); intros [l h] SF Hin; cbn [fst snd] in Hin;
        unfold safeA in SF; cbn [fst snd] in SF; rewrite !shadow_divI in SF by (clear - LOS LOA AL SBc FP; lia);
        destruct SF as [SF|[SF|SF]];
        [ apply NP, PPV; clear - SF Hin; lia | apply NP, PS; clear - SF Hin; lia |];
        unfold AMalloc_iface.aclient_addr, ABase.in_ranges, ABase.in_block, ABase.in_fake in CA;
        destruct CA as [CA|[(iv & Hiv & CA)|[(b & Hb & CA)|(a' & [CA|[(iv & Hiv & CA)|(c & A & n & Hb & CA)]] & ->)]]]).
    3: (destruct SF as [SF|[SF|[SF|[SF|SF]]]];
        [ first [solve [clear - CA SF Hin; lia]| clear - CA SF Hin SPH LOS LOA AL AH F64 FP ABK AF1 AF2 FIN1 FLB SBc; dq_lia]
        | first [solve [clear - CA SF Hin SBc LOS LOA AL; dq_lia]| clear - CA SF Hin SPH LOS LOA AL AH F64 FP ABK AF1 AF2 FIN1 FLB SBc; dq_lia]
        | first [solve [clear - CA SF Hin ABK LOS LOA AL; lia]| clear - CA SF Hin SPH LOS LOA AL AH F64 FP ABK AF1 AF2 FIN1 FLB SBc; dq_lia]
        | first [solve [clear - CA SF Hin ABK AL AH LOS LOA; dq_lia]| clear - CA SF Hin SPH LOS LOA AL AH F64 FP ABK AF1 AF2 FIN1 FLB SBc; dq_lia]
        | first [solve [clear - CA SF Hin FLB LOS LOA AL; lia]| clear - CA SF Hin SPH LOS LOA AL AH F64 FP ABK AF1 AF2 FIN1 FLB SBc; dq_lia] ]).
    3: (pose proof (CB iv Hiv) as CBi; destruct SF as [SF|[SF|[SF|[SF|SF]]]];
        [ first [solve [clear - CA CBi SF Hin SBc LOS LOA AL; lia]| clear - CA CBi SF Hin SPH LOS LOA AL AH F64 FP ABK AF1 AF2 FIN1 FLB SBc; dq_lia]
        | first [solve [clear - CA CBi SF Hin SBc LOS LOA AL; dq_lia]| clear - CA CBi SF Hin SPH LOS LOA AL AH F64 FP ABK AF1 AF2 FIN1 FLB SBc; dq_lia]
        | first [solve [clear - CA CBi SF Hin ABK; lia]| clear - CA CBi SF Hin SPH LOS LOA AL AH F64 FP ABK AF1 AF2 FIN1 FLB SBc; dq_lia]
        | first [solve [clear - CA CBi SF Hin FP; dq_lia]| clear - CA CBi SF Hin SPH LOS LOA AL AH F64 FP ABK AF1 AF2 FIN1 FLB SBc; dq_lia]
        | apply FLCI; exists iv; split; [exact Hiv| clear - CA SF Hin; lia] ]).
    3: (pose proof (BB b Hb) as (Bk & Bs & BF & Bfl); destruct SF as [SF|[SF|[SF|[SF|SF]]]];
        [ first [solve [clear - CA Bk SF Hin SBc LOS LOA AL; lia]| clear - CA Bk Bs BF Bfl SF Hin SPH LOS LOA AL AH F64 FP ABK SBc; dq_lia]
        | first [solve [clear - CA Bk SF Hin SBc SPH LOS LOA AL; dq_lia]| clear - CA Bk Bs BF Bfl SF Hin SPH LOS LOA AL AH F64 FP ABK SBc; dq_lia]
        | first [solve [clear - CA BF SF Hin; lia]| clear - CA Bk Bs BF Bfl SF Hin SPH LOS LOA AL AH F64 FP ABK SBc; dq_lia]
        | first [solve [clear - CA Bk SF Hin ABK FP AL AH; dq_lia]| clear - CA Bk Bs BF Bfl SF Hin SPH LOS LOA AL AH F64 FP ABK SBc; dq_lia]
        | first [solve [clear - CA Bfl SF Hin; lia]| clear - CA Bk Bs BF Bfl SF Hin SPH LOS LOA AL AH F64 FP ABK SBc; dq_lia] ]).
    3: (rewrite shad_divI in Hin, NW by (clear - CA AL; lia); destruct SF as [SF|[SF|[SF|[SF|SF]]]];
        [ first [solve [clear - CA SF Hin SBc LOS LOA AL; dq_lia]| clear - CA SF Hin SPH LOS LOA AL AH F64 FP ABK AF1 AF2 FIN1 FLB SBc NW; dq_lia]
        | first [solve [clear - SF Hin NW; lia]| clear - CA SF Hin SPH LOS LOA AL AH F64 FP ABK AF1 AF2 FIN1 FLB SBc NW; dq_lia]
        | first [solve [clear - CA SF Hin ABK AL; dq_lia]| clear - CA SF Hin SPH LOS LOA AL AH F64 FP ABK AF1 AF2 FIN1 FLB SBc NW; dq_lia]
        | first [solve [clear - CA SF Hin ABK AL; dq_lia]| clear - CA SF Hin SPH LOS LOA AL AH F64 FP ABK AF1 AF2 FIN1 FLB SBc NW; dq_lia]
        | first [solve [clear - CA SF Hin FLB AL; dq_lia]| clear - CA SF Hin SPH LOS LOA AL AH F64 FP ABK AF1 AF2 FIN1 FLB SBc NW; dq_lia] ]).
    3: (pose proof (CB iv Hiv) as CBi; rewrite shad_divI in Hin by (clear - CA CBi; lia); destruct SF as [SF|[SF|[SF|[SF|SF]]]];
        [ first [solve [clear - CA CBi SF Hin SBc LOS LOA AL; dq_lia]| clear - CA CBi SF Hin SPH LOS LOA AL AH F64 FP ABK AF1 AF2 FIN1 FLB SBc NW; dq_lia]
        | first [solve [clear - CA CBi SF Hin SBc LOS LOA AL; dq_lia]| clear - CA CBi SF Hin SPH LOS LOA AL AH F64 FP ABK AF1 AF2 FIN1 FLB SBc NW; dq_lia]
        | first [solve [clear - CA CBi SF Hin ABK; dq_lia]| clear - CA CBi SF Hin SPH LOS LOA AL AH F64 FP ABK AF1 AF2 FIN1 FLB SBc NW; dq_lia]
        | first [solve [clear - CA CBi SF Hin ABK F64; dq_lia]| clear - CA CBi SF Hin SPH LOS LOA AL AH F64 FP ABK AF1 AF2 FIN1 FLB SBc NW; dq_lia]
        | first [solve [clear - CA CBi SF Hin FLB; dq_lia]| clear - CA CBi SF Hin SPH LOS LOA AL AH F64 FP ABK AF1 AF2 FIN1 FLB SBc NW; dq_lia] ]).
    3: (pose proof (BB _ Hb) as (Bk & Bs & BF & Bfl); cbn [ABase.ab_addr ABase.ab_size] in Bk, Bs, BF, Bfl;
        rewrite shad_divI in Hin by (clear - CA Bk; lia); destruct SF as [SF|[SF|[SF|[SF|SF]]]];
        [ first [solve [clear - CA Bk SF Hin SBc LOS LOA AL AH; dq_lia]| clear - CA Bk Bs BF SF Hin SPH LOS LOA AL AH F64 FP ABK FLB SBc NW; dq_lia]
        | first [solve [clear - CA Bk SF Hin SBc LOS LOA AL; dq_lia]| clear - CA Bk Bs BF SF Hin SPH LOS LOA AL AH F64 FP ABK FLB SBc NW; dq_lia]
        | first [solve [clear - CA Bk SF Hin ABK AL AH; dq_lia]| clear - CA Bk Bs BF SF Hin SPH LOS LOA AL AH F64 FP ABK FLB SBc NW; dq_lia]
        | first [solve [clear - CA BF SF Hin F64; dq_lia]| clear - CA Bk Bs BF SF Hin SPH LOS LOA AL AH F64 FP ABK FLB SBc NW; dq_lia]
        | first [solve [clear - CA Bk SF Hin FLB AL AH; dq_lia]| clear - CA Bk Bs BF SF Hin SPH LOS LOA AL AH F64 FP ABK FLB SBc NW; dq_lia] ]).
    (* the entry: off its ranges (agree_out), or inside a live block / a fake frame's shadow (fk_keep) *)
    all: unfold AMalloc_iface.aclient_addr, ABase.in_ranges in CA.
    all: destruct CA as [CA|[(iv & Hiv & CA)|[CA|(a' & [CA|[(iv & Hiv & CA)|CA]] & ->)]]].
    all: try exact (FKE a Ha (or_introl CA)).
    all: try (apply (FKE _ Ha); right; exists a'; split;
              [exact CA| unfold AsanEmbed.shad, AsanEmbed.ASHOFF, shadow_of, SHB; lia]).
    all: try (pose proof (CB iv Hiv) as CBi).
    all: apply AGE; rewrite wa_unsigned by lia.
    all: cbn [FrameA.fake_out stk_out app MemRel.in_franges]; unfold nshz, AFake_iface.FAKESZ.
    all: rewrite ?shad_divI in NW |- * by (first [solve [clear - CA AL; lia]| solve [clear - CA CBi; lia]| lia]).
    all: rewrite !shadow_divI by (first [solve [clear - LOS LOA AL SBc AF1 FP; lia]| lia]);
         rewrite !Z.shiftr_div_pow2 by (clear - AL; lia); change (2 ^ 3) with 8.
    all: first [clear - CA CBi NW SPH LOS LOA AL AH AF1 AF2 FKB SBc SP16| clear - CA NW SPH LOS LOA AL AH AF1 AF2 FKB SBc SP16].
    all: intros [H|[H|[H|[H|[H|[]]]]]]; dq_lia.
  Qed.

  (** the stack's shadow window under sp zero at the end: __asan_memset's part from the blocks, the rest kept *)
  Lemma szX_closeA : forall L (LB0 : list ablock) (m mE mX : mem) (SP lo SB F pv S : Z) Wall,
    placeA L LB0 F (fflag L 0 F) ->
    ATOP + 4096 <= lo -> HIGHMEM_LO <= lo -> lo + 4352 <= SP -> SP <= 2 ^ 47 -> SP mod 16 = 0 ->
    (SB = SP - 224 \/ SB = SP - 240) -> 0 < F -> ABase.ablk F (F + 64) ->
    ABase.AIMG_HI <= ABase.al_fake L -> ABase.al_fake L + AFake_iface.FAKESZ <= ATOP ->
    ABase.ablk (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ) ->
    amem_rng pv 112 -> amem_rng S 7176 ->
    MemRel.agree_out (FrameA.fake_out L ++ stk_out SB 4096 ++ [(SP - 256, 256)]) m mE ->
    munch Wall mE mX -> Forall (safeA pv S SP SB F (fflag L 0 F)) Wall ->
    stk_shz0 psegs m SP 4352 -> stk_shz0 psegs mX SB 4096 -> stk_shz0 psegs mX SP 4352.
  Proof.
    intros L LB0 m mE mX SP lo SB F pv S Wall (_ & _ & FLB & _) LOA LOH LOS SPH SP16 SBc FP ABK AF1 AF2 FKB PVM SM
      AGE MUX SAFE SZ0 SZX.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    set (fl := fflag L 0 F) in *.
    pose proof SZ0 as SZ0'. unfold stk_shz0, shz0, u8ro in SZ0' |- *. destruct SZ0' as (B0 & B1 & _).
    split; [exact B0|]. split; [exact B1|].
    assert (EN : nshz (SP - 4352) 4352 = 544%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace (SP - 4352 + 4352 - 1) with (SP - 1) by lia. clear - SP16 LOS LOA AL. Z.div_mod_to_equations.
      assert (E : SP / 8 * 8 = SP) by (Z.div_mod_to_equations; lia). lia. }
    intros i Hi. rewrite repeat_length, EN in Hi. rewrite nth_error_repeat by (rewrite EN; exact Hi).
    rewrite shadow_divI by lia.
    unfold amem_rng, ABase.ablk, ABase.AIMG_HI, ABase.KLS, HIGHMEM_LO, SHB in *. unfold AFake_iface.FAKESZ in AF2, FKB.
    set (x := (SP - 4352) / 8 + 2147450880 + Z.of_nat i).
    assert (XR : (SP - 4352) / 8 + 2147450880 <= x < (SP - 4352) / 8 + 2147450880 + 544) by (unfold x; lia).
    clearbody x.
    assert (X0 : 0 <= (SP - 4352) / 8) by (apply Z.div_pos; lia).
    rewrite ref_mrd_overlay by (rewrite wa_unsigned by (clear - XR X0 SPH; dq_lia); right; cbn; lia).
    destruct (Z_le_gt_dec ((SB - 4096) / 8 + 2147450880) x) as [W1|W1];
      [destruct (Z_lt_le_dec x (SB / 8 + 2147450880)) as [W2|W2]|].
    1: { apply (shz0_byteI mX (SB - 4096) 4096 x SZX); [lia| clear - SBc SP16; Z.div_mod_to_equations; lia| reflexivity|].
         rewrite shadow_divI by lia. split; [lia|]. clear - W2 SBc LOS LOA AL. Z.div_mod_to_equations. lia. }
    all: assert (NW : ~ ((SB - 4096) / 8 + 2147450880 <= x < SB / 8 + 2147450880)) by lia.
    all: clear W1; try clear W2.
    all: rewrite (MUX (wa x)).
    (*     (speed edition): each old `2,4:` sentence as one sentence per goal; side conditions over their own facts;
       the range closers by dq_lia *)
    2: (rewrite wa_unsigned by (clear - XR X0 SPH; dq_lia); apply (outside_safeA _ Wall x SAFE); intros [l h] SF Hin;
        cbn [fst snd] in Hin; unfold safeA in SF; cbn [fst snd] in SF;
        rewrite !shadow_divI in SF by (clear - LOS LOA AL SBc FP; lia);
        clear - SF Hin XR NW X0 PVM SM SBc SPH LOS LOA AL AH ABK FLB FP SP16;
        destruct SF as [SF|[SF|[SF|[SF|[SF|[SF|SF]]]]]];
        dq_lia).
    3: (rewrite wa_unsigned by (clear - XR X0 SPH; dq_lia); apply (outside_safeA _ Wall x SAFE); intros [l h] SF Hin;
        cbn [fst snd] in Hin; unfold safeA in SF; cbn [fst snd] in SF;
        rewrite !shadow_divI in SF by (clear - LOS LOA AL SBc FP; lia);
        clear - SF Hin XR NW X0 PVM SM SBc SPH LOS LOA AL AH ABK FLB FP SP16;
        destruct SF as [SF|[SF|[SF|[SF|[SF|[SF|SF]]]]]];
        dq_lia).
    all: rewrite (AGE (wa x)).
    2: (rewrite wa_unsigned by (clear - XR X0 SPH; dq_lia);
        cbn [FrameA.fake_out stk_out app MemRel.in_franges]; unfold nshz, AFake_iface.FAKESZ;
        rewrite !shadow_divI by (first [solve [clear - LOS LOA AL SBc AF1 FP; lia]| lia]);
        rewrite !Z.shiftr_div_pow2 by (clear - AL; lia); change (2 ^ 3) with 8;
        clear - XR NW X0 SBc SPH LOS LOA AL AH AF1 AF2 FKB SP16;
        intros [H|[H|[H|[H|[H|[]]]]]]; dq_lia).
    3: (rewrite wa_unsigned by (clear - XR X0 SPH; dq_lia);
        cbn [FrameA.fake_out stk_out app MemRel.in_franges]; unfold nshz, AFake_iface.FAKESZ;
        rewrite !shadow_divI by (first [solve [clear - LOS LOA AL SBc AF1 FP; lia]| lia]);
        rewrite !Z.shiftr_div_pow2 by (clear - AL; lia); change (2 ^ 3) with 8;
        clear - XR NW X0 SBc SPH LOS LOA AL AH AF1 AF2 FKB SP16;
        intros [H|[H|[H|[H|[H|[]]]]]]; dq_lia).
    all: apply (shz0_byteI m (SP - 4352) 4352 x SZ0);
           [first [solve [clear - LOS LOA AL; lia]| lia]| clear - SP16; Z.div_mod_to_equations; lia| reflexivity|].
    all: rewrite shadow_divI by (first [solve [clear - LOS LOA AL; lia]| lia]); change (4352 / 8) with 544;
         first [solve [clear - XR; lia]| lia].
  Qed.

  (** zlib 1.4: the same at the 1.4 window ISYNC_STACK_A = 224 + 32 + (144 + 8192) = 8592 *)
  Lemma szX_close14A : forall L (LB0 : list ablock) (m mE mX : mem) (SP lo SB F pv S : Z) Wall,
    placeA L LB0 F (fflag L 0 F) ->
    ATOP + 4096 <= lo -> HIGHMEM_LO <= lo -> lo + 8592 <= SP -> SP <= 2 ^ 47 -> SP mod 16 = 0 ->
    (SB = SP - 224 \/ SB = SP - 240) -> 0 < F -> ABase.ablk F (F + 64) ->
    ABase.AIMG_HI <= ABase.al_fake L -> ABase.al_fake L + AFake_iface.FAKESZ <= ATOP ->
    ABase.ablk (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ) ->
    amem_rng pv 112 -> amem_rng S 7176 ->
    MemRel.agree_out (FrameA.fake_out L ++ stk_out SB 4096 ++ [(SP - 256, 256)]) m mE ->
    munch Wall mE mX -> Forall (safeA pv S SP SB F (fflag L 0 F)) Wall ->
    stk_shz0 psegs m SP 8592 -> stk_shz0 psegs mX SB 4096 -> stk_shz0 psegs mX SP 8592.
  Proof.
    intros L LB0 m mE mX SP lo SB F pv S Wall (_ & _ & FLB & _) LOA LOH LOS SPH SP16 SBc FP ABK AF1 AF2 FKB PVM SM
      AGE MUX SAFE SZ0 SZX.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    set (fl := fflag L 0 F) in *.
    pose proof SZ0 as SZ0'. unfold stk_shz0, shz0, u8ro in SZ0' |- *. destruct SZ0' as (B0 & B1 & _).
    split; [exact B0|]. split; [exact B1|].
    assert (EN : nshz (SP - 8592) 8592 = 1074%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace (SP - 8592 + 8592 - 1) with (SP - 1) by lia. clear - SP16 LOS LOA AL. Z.div_mod_to_equations.
      assert (E : SP / 8 * 8 = SP) by (Z.div_mod_to_equations; lia). lia. }
    intros i Hi. rewrite repeat_length, EN in Hi. rewrite nth_error_repeat by (rewrite EN; exact Hi).
    rewrite shadow_divI by lia.
    unfold amem_rng, ABase.ablk, ABase.AIMG_HI, ABase.KLS, HIGHMEM_LO, SHB in *. unfold AFake_iface.FAKESZ in AF2, FKB.
    set (x := (SP - 8592) / 8 + 2147450880 + Z.of_nat i).
    assert (XR : (SP - 8592) / 8 + 2147450880 <= x < (SP - 8592) / 8 + 2147450880 + 1074) by (unfold x; lia).
    clearbody x.
    assert (X0 : 0 <= (SP - 8592) / 8) by (apply Z.div_pos; lia).
    rewrite ref_mrd_overlay by (rewrite wa_unsigned by (clear - XR X0 SPH; dq_lia); right; cbn; lia).
    destruct (Z_le_gt_dec ((SB - 4096) / 8 + 2147450880) x) as [W1|W1];
      [destruct (Z_lt_le_dec x (SB / 8 + 2147450880)) as [W2|W2]|].
    1: { apply (shz0_byteI mX (SB - 4096) 4096 x SZX); [lia| clear - SBc SP16; Z.div_mod_to_equations; lia| reflexivity|].
         rewrite shadow_divI by lia. split; [lia|]. clear - W2 SBc LOS LOA AL. Z.div_mod_to_equations. lia. }
    all: assert (NW : ~ ((SB - 4096) / 8 + 2147450880 <= x < SB / 8 + 2147450880)) by lia.
    all: clear W1; try clear W2.
    all: rewrite (MUX (wa x)).
    (*     (speed edition): each old `2,4:` sentence as one sentence per goal; side conditions over their own facts;
       the range closers by dq_lia *)
    2: (rewrite wa_unsigned by (clear - XR X0 SPH; dq_lia); apply (outside_safeA _ Wall x SAFE); intros [l h] SF Hin;
        cbn [fst snd] in Hin; unfold safeA in SF; cbn [fst snd] in SF;
        rewrite !shadow_divI in SF by (clear - LOS LOA AL SBc FP; lia);
        clear - SF Hin XR NW X0 PVM SM SBc SPH LOS LOA AL AH ABK FLB FP SP16;
        destruct SF as [SF|[SF|[SF|[SF|[SF|[SF|SF]]]]]];
        dq_lia).
    3: (rewrite wa_unsigned by (clear - XR X0 SPH; dq_lia); apply (outside_safeA _ Wall x SAFE); intros [l h] SF Hin;
        cbn [fst snd] in Hin; unfold safeA in SF; cbn [fst snd] in SF;
        rewrite !shadow_divI in SF by (clear - LOS LOA AL SBc FP; lia);
        clear - SF Hin XR NW X0 PVM SM SBc SPH LOS LOA AL AH ABK FLB FP SP16;
        destruct SF as [SF|[SF|[SF|[SF|[SF|[SF|SF]]]]]];
        dq_lia).
    all: rewrite (AGE (wa x)).
    2: (rewrite wa_unsigned by (clear - XR X0 SPH; dq_lia);
        cbn [FrameA.fake_out stk_out app MemRel.in_franges]; unfold nshz, AFake_iface.FAKESZ;
        rewrite !shadow_divI by (first [solve [clear - LOS LOA AL SBc AF1 FP; lia]| lia]);
        rewrite !Z.shiftr_div_pow2 by (clear - AL; lia); change (2 ^ 3) with 8;
        clear - XR NW X0 SBc SPH LOS LOA AL AH AF1 AF2 FKB SP16;
        intros [H|[H|[H|[H|[H|[]]]]]]; dq_lia).
    3: (rewrite wa_unsigned by (clear - XR X0 SPH; dq_lia);
        cbn [FrameA.fake_out stk_out app MemRel.in_franges]; unfold nshz, AFake_iface.FAKESZ;
        rewrite !shadow_divI by (first [solve [clear - LOS LOA AL SBc AF1 FP; lia]| lia]);
        rewrite !Z.shiftr_div_pow2 by (clear - AL; lia); change (2 ^ 3) with 8;
        clear - XR NW X0 SBc SPH LOS LOA AL AH AF1 AF2 FKB SP16;
        intros [H|[H|[H|[H|[H|[]]]]]]; dq_lia).
    all: apply (shz0_byteI m (SP - 8592) 8592 x SZ0);
           [first [solve [clear - LOS LOA AL; lia]| lia]| clear - SP16; Z.div_mod_to_equations; lia| reflexivity|].
    all: rewrite shadow_divI by (first [solve [clear - LOS LOA AL; lia]| lia]); change (8592 / 8) with 1074;
         first [solve [clear - XR; lia]| lia].
  Qed.


  (** zlib 1.4: the image's data (the     cells live there) is untouched from the call's memory m to mX *)
  Lemma img_keepA : forall L (m mE mX : mem) (SP SB F pv S : Z) Wall,
    (SB = SP - 224 \/ SB = SP - 240) -> HIGHMEM_LO <= SP - 8592 -> SP <= 2 ^ 47 -> 0 < F -> ABase.ablk F (F + 64) ->
    ABase.AIMG_HI <= ABase.al_fake L -> ABase.AIMG_HI <= fflag L 0 F ->
    amem_rng pv 112 -> amem_rng S 7176 -> AddrA.img_hi <= pv -> AddrA.img_hi <= S ->
    MemRel.agree_out (FrameA.fake_out L ++ stk_out SB 4096 ++ [(SP - 256, 256)]) m mE ->
    munch Wall mE mX -> Forall (safeA pv S SP SB F (fflag L 0 F)) Wall ->
    forall x, AddrA.img_lo <= x < AddrA.img_hi -> mX (wa x) = m (wa x).
  Proof.
    intros L m mE mX SP SB F pv S Wall SBc LOH SPH FP ABK AF1 FLH PVM SM PVI SI AGE MUX SAFE x Hx.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold amem_rng, ABase.ablk, ABase.AIMG_HI, ABase.KLS, HIGHMEM_LO, SHB in *.
    rewrite (MUX (wa x)).
    2: { rewrite wa_unsigned by lia. apply (outside_safeA _ Wall x SAFE). intros [l h] SF Hin. cbn [fst snd] in Hin.
         unfold safeA in SF. cbn [fst snd] in SF. rewrite !shadow_divI in SF by lia.
         clear - SF Hin Hx PVI SI SBc LOH SPH ABK FP FLH.
         destruct SF as [SF|[SF|[SF|[SF|[SF|[SF|SF]]]]]]; Z.div_mod_to_equations; lia. }
    apply (AGE (wa x)). rewrite wa_unsigned by lia.
    cbn [FrameA.fake_out stk_out app MemRel.in_franges]. unfold nshz, AFake_iface.FAKESZ.
    rewrite !shadow_divI by lia. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    clear - Hx SBc LOH SPH AF1. intros [H|[H|[H|[H|[H|[]]]]]]; Z.div_mod_to_equations; lia.
  Qed.

  (** zlib 1.4: the call's post (A_isyncStmt.isync_postA over the hooked row) on an exit that called no hook: the
      D-state and the library list unchanged (the window kept, so ir2_frA frees nothing), the footprint the same; the
      rest from the entry's post, the later blocks' munch over safe ranges, the heap and the representation at mX *)
  Lemma post_none14A : forall L RNG (d : dstate aptrA DslZlib.zt DslZlib.zobj) (s : PStateA) (LB LBL : list ablk3)
      (FK : list ablock) HA (m mE mX : mem)
      (ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32)
      (SP lo pv inp no ao S SB F : Z) (J jk : list byte) (inb : list Z) (z : zstrm) (ist ist' : inflate_state) (zr : ZRet)
      (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (Wall : list (Z * Z)),
    is_window_blk ist' = is_window_blk ist -> LibRepA.inf_blksA ist' = LibRepA.inf_blksA ist ->
    AHEAPa L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) m -> stk psegs m lo SP ->
    ATOP + 4096 <= lo -> HIGHMEM_LO <= lo -> lo + 8592 <= SP -> SP <= 2 ^ 47 -> SP mod 16 = 0 ->
    stk_shz0 psegs m SP 8592 -> frm0 fc -> aef_cells psegs PAEF_BLOCK PAEF_EXT m d ->
    ABase.ablk (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ) ->
    amem_rng pv 112 -> amem_rng S 7176 -> AddrA.img_hi <= pv -> AddrA.img_hi <= S ->
    A_isyncEntA.isync_ent_postA AI L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) m mE SP lo SB F J jk
      ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
    munch Wall mE mX -> wmono psegs mE mX -> Forall (safeA pv S SP SB F (fflag L 0 F)) Wall ->
    AHEAPa L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) mX -> mem_inv psegs mX -> stk_shz0 psegs mX SB 4096 ->
    (forall x, pv <= x < pv + 112 -> A_isyncStmt.isyncX (LibRepA.bmapA (d_blocks d) LBL) pv ist x) ->
    (forall x, S <= x < S + 7176 -> A_isyncStmt.isyncX (LibRepA.bmapA (d_blocks d) LBL) pv ist x) ->
    -2^31 <= zr_rc zr < 2^31 -> 0 <= zr_consumed zr <= ZIface.zlength inb ->
    ZiRepA.srep_infA mX (LibRepA.bmapA (d_blocks d) LBL) HA pv (zr_strm zr) ist' ->
    A_isyncStmt.zi_cursorsA mX pv (inp + zr_consumed zr) (ZIface.zlength inb - zr_consumed zr) no ao ->
    (InflateCarDef.CAR ist -> InflateCarDef.CAR ist') -> InflateCarReq.CARq ist' ->
    A_isyncStmt.isync_postA AI ra (wz SP) gp (wz RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK HA
      lo pv inp no ao inb z ist m ((ist', zr), d) s RNG
      (MS (mkR ra (wz SP) gp (wz RATP_A) y5 y6 y7 s0 s1 (wz (zr_rc zr)) y11 y12 y13 y14 y15 y16 y17
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 y28 y29 y30 y31)
          FR (ret_pc ra) fc None mX (seg_rom psegs)).
  Proof.
    intros L RNG d s LB LBL FK HA m mE mX ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc SP lo pv inp no ao S SB F J jk
      inb z ist ist' zr y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 Wall
      EWB IBX HP ST LOA LOH LOS SPH SP16 SZ0 FRM0 AEF FKB PVM SM PVI SI POST MUX WMX SAFE HPX MIX SZX PPV PS RRC RCO
      SRX CURX CARI CQX.
    assert (EFR : A_irwStmt.ir2_frA ist ist' = []).
    { unfold A_irwStmt.ir2_frA. rewrite EWB. destruct (is_window_blk ist); reflexivity. }
    pose proof POST as (SBc & SB32 & FP & F64 & ABK & FIN1 & FIN2 & HAE & MIE & RTE & STE & SZE & GRE & FKE & AGE
                        & FRC & SHC & FRS & CSV).
    pose proof (AMalloc_iface.AI_layout AI _ _ _ _ _ HP) as (_ & _ & _ & _ & _ & _ & AF1 & AF2).
    pose proof (placeAI L RNG (psa_m s) _ mE F HAE FKB) as PLC.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (AF2' : ABase.al_fake L + AFake_iface.FAKESZ <= ATOP) by (unfold AFake_iface.FAKESZ; lia).
    assert (WMT : wmono psegs m mX) by (eapply wmono_trans; [exact (ShadowKitA.wmono_grow psegs m mE GRE)| exact WMX]).
    assert (LOS4 : lo + 4352 <= SP) by lia.
    assert (SZ04 : stk_shz0 psegs m SP 4352).
    { unfold stk_shz0 in SZ0 |- *.
      apply (ShadowKitA.shz0_sub psegs m (SP - 8592) 8592 (SP - 4352) 4352);
        [unfold HIGHMEM_LO in LOH; lia| lia| lia| lia| lia| exact SZ0]. }
    pose proof PLC as (_ & _ & FLB & _).
    assert (FLH : ABase.AIMG_HI <= fflag L 0 F)
      by (clear - FLB AF1; unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS in *; lia).
    assert (IMK : forall x, AddrA.img_lo <= x < AddrA.img_hi -> mX (wa x) = m (wa x))
      by exact (img_keepA L m mE mX SP SB F pv S Wall SBc ltac:(unfold HIGHMEM_LO in *; lia) SPH FP ABK AF1 FLH PVM SM
                  PVI SI AGE MUX SAFE).
    unfold A_isyncStmt.isync_postA. rewrite EFR. cbn [LibRepA.lremsA LibRepA.bremsA app].
    split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_refl|].
    exists y5, y6, y7, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, FR, fc, mX.
    unfold HIGHMEM_LO in LOH. rewrite unsigned_lit by lia.
    split; [reflexivity|]. split; [exact FRM0|].
    split; [destruct d; reflexivity|].
    split; [exact HPX|]. split; [reflexivity|].
    split.
    { (* the     cells: in the image's data, untouched *)
      destruct AEF as (AE0 & AE4 & AE16 & (rest & RL & AEX)).
      unfold PAEF_BLOCK, PAEF_EXT in *.
      refine (conj _ (conj _ (conj _ (ex_intro _ rest (conj RL _))))).
      (*     (speed edition): one sentence per cell group, each from its own fact *)
      1: eapply ZiRepLawsA.rw_cells_keepK; [first [exact AE0| eassumption]|].
      2: eapply ZiRepLawsA.rw_cells_keepK; [first [exact AE4| eassumption]|].
      3: eapply ZiRepLawsA.rw_cells_keepK; [first [exact AE16| eassumption]|].
      4: eapply ZiRepLawsA.rw_cells_keepK; [first [exact AEX| eassumption]|].
      all: intros x Hx; apply IMK; cbn [cells_size csize Nat.add] in Hx; rewrite ?length_app, ?length_map in Hx;
           first [solve [clear - Hx; lia]| solve [clear - Hx RL; lia]| lia]. }
    split; [exact MIX|].
    split.
    { apply (A_updwinF.rt_cellsA_eq_on mE mX RTE). intros x Hx. apply MUX. apply (outside_safeA _ Wall _ SAFE).
      intros [l h] SF Hin. cbn [fst snd] in Hin. unfold safeA in SF. cbn [fst snd] in SF.
      rewrite !shadow_divI in SF by lia.
      unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS in FLB, ABK, AF1.
      clear - SF Hin Hx PVI SI SBc LOS LOA AL FLB ABK AF1 FIN1 FP. Z.div_mod_to_equations. lia. }
    split; [exact (A_isyncKitA.stk_wmonoI m mX lo SP ST WMT ltac:(lia))|].
    split; [exact (szX_close14A L _ m mE mX SP lo SB F pv S Wall PLC LOA ltac:(unfold HIGHMEM_LO; lia) LOS SPH SP16 SBc FP ABK
                     AF1 AF2' FKB PVM SM AGE MUX SAFE SZ0 SZX)|].
    split.
    { intros a Ha CA NX. split; [| apply WMT].
      exact (client_keepA L _ m mE mX SP lo SB F pv S _ Wall PLC LOA ltac:(unfold HIGHMEM_LO; lia) LOS4 SPH SP16 SBc FP F64 ABK
               FIN1 AF1 AF2' FKB FKE AGE MUX SAFE SZ04 SZX PPV PS a Ha CA NX). }
    split; [exact RRC|]. split; [exact RCO|].
    split; [rewrite IBX; apply Permutation_refl|].
    split; [exact SRX|]. split; [exact CURX|]. split; [exact CARI| exact CQX].
  Qed.
  (* zlib 1.4 (mmap-port           ): the 1.3.1 post builder post_closeA (over the pure row's isync_postA) is retired
     with that post; the 1.4 post (A_isyncStmt.isync_postA over the hooked row: the D-state, the library list, the
     reset's frees, the fpk /     / CAR lines) is built in A_isyncA from client_keepA / szX_closeA above. *)
End CloseA.


