(*                      (lent reviewer for          ,                   ): AU SPEED EDITION of                          =          's AU port with the A twin's image-free proof / settings hunks (                               ;                     PATH / IMAGE / header lines from the AU port, PROOF / SETTINGS from the A twin; no statement line changed). Unbuilt: for           to adopt, build and publish. *)
(*            (shared C5               , rules                ):                           ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                              2 border Require(s) re-pointed at the twin's D17b/ texts, 3 line(s) changed; nothing else differs *)
(* BOTH-image text Both/DUA/Zi/A_ientX.v (b5 (                ), seat of             ,           ), handed in in
                         NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a twin by conversion from today's template: Require lines and module paths of bound texts
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(*         (ENT = A_infwJRe.infw_entry2A, part X): ENT's model clauses. From the stream's carrier CAR at the arm-level
   state ist, its SEQ twin sT (U's ZiInflCarU.CAR_SEQ carries CAR across SEQ),       's `is_mode ist <> SYNC` and the
   twin's head id 0 (hp = 0): LXA at the padded entry W1A sT c, the mode range HEAD .. MEM, the window bound 2^15, and
   UIc / WCL of the twin. The window: WCL gives wbits = 0 -> no window, LXSw gives wbits >= 8 otherwise, so the window
   is 0 bytes or 2^wbits in [256, 2^15]. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateInv InflateInvW
  InflateInvC InflateInvCall InflateCarDef InflateInvApi.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateCarrier InflateIeq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiRepU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiInflCarU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_En5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_CallH.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma iset_head0X : forall s, is_head s = 0 -> iset_head s 0 = s.
Proof. intros [] H. cbn in H. subst. reflexivity. Qed.

Lemma ism_fieldsX : forall s m, is_mode (iset_mode s m) = m /\ is_wrap (iset_mode s m) = is_wrap s
  /\ is_wbits (iset_mode s m) = is_wbits s /\ is_flags (iset_mode s m) = is_flags s
  /\ is_havedict (iset_mode s m) = is_havedict s /\ is_back (iset_mode s m) = is_back s.
Proof. intros [] m. repeat split. Qed.

Lemma isk_rangesX : forall s, ZiRepA.isk_rangesA s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi.ZiRepU.isk_ranges s.
Proof. intros s H. exact H. Qed.

(** the twin's carrier, from the arm-level state's across SEQ *)
Lemma car_twinX : forall ist sT, CAR ist -> InflateIeq.SEQ ist sT -> ZiRepA.isk_rangesA sT -> CAR sT.
Proof. intros ist sT C Q R. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi.ZiInflCarU.CAR_SEQ ist sT C Q (isk_rangesX sT R)). Qed.

Section ModelX.
  Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

  Lemma ent_modelA : forall (v : icvA) (ist sT : inflate_state) (inb : list Z) (out_cap : Z) (z : zstrm),
    CAR ist -> InflateIeq.SEQ ist sT -> is_mode ist <> SYNC -> ZiRepA.isk_rangesA sT -> is_head sT = 0 ->
    ca_NI v = zlength inb + 4 -> ca_WN v = arr_len (is_window sT) -> -1 <= zs_msg z <= 27 ->
    let c := InflA_CallH.cpA [0; 0; 0; 0] (mkZCall inb out_cap z) in
    LXA v (InflA_En5a.W1A sT c) /\ HEAD <= is_mode sT <= MEM /\ arr_len (is_window sT) <= 2 ^ 15
    /\ UIc sT /\ WCL sT.
  Proof using .   (*           R-pin (            (b)): the list its proof uses *)
    intros v ist sT inb out_cap z CI SQ NS RG H0 ENI EWN MSG c.
    pose proof (car_twinX ist sT CI SQ RG) as CT.
    destruct (proj1 (InflateCarrier.CAR_UIc sT) CT) as (UT & WT & W15 & _ & LX).
    rewrite (iset_head0X sT H0) in UT.
    (* the twin keeps the mode *)
    assert (EM : is_mode sT = is_mode ist).
    { pose proof SQ as (EC & _). unfold InflateIeq.icoreq in EC. injection EC as E1. exact E1. }
    assert (MR : HEAD <= is_mode sT <= MEM).
    { destruct RG as ((R1 & R2) & _). rewrite EM in R1, R2 |- *. unfold HEAD, MEM, SYNC in *. lia. }
    assert (NST : is_mode sT <> SYNC) by (rewrite EM; exact NS).
    (* the window *)
    pose proof UT as ((_ & _ & WS) & _).
    assert (WIN : arr_len (is_window sT) = 0 \/ (8 <= is_wbits sT <= 15 /\ arr_len (is_window sT) = 2 ^ is_wbits sT)).
    { destruct (is_window_blk sT) as [b|] eqn:EB.
      - destruct WS as (EL & _). right. split; [| exact EL].
        destruct LX as (_ & LW & _). destruct LW as [(Wz & _) | Wr]; [| lia].
        exfalso. destruct (WT Wz) as (_ & _ & EN). rewrite EB in EN. discriminate.
      - destruct WS as (EL & _). left. exact EL. }
    assert (WB : arr_len (is_window sT) <= 2 ^ 15).
    { destruct WIN as [E | (Wr & E)]; rewrite E; [lia|]. apply Z.pow_le_mono_r; lia. }
    split; [| split; [exact MR| split; [exact WB| split; [exact UT| exact WT]]]].
    (* LXA at the padded entry *)
    unfold LXA, InflA_En5a.W1A. cbn [w_s w_c w_r ir_in ir_ret ir_out ir_left].
    rewrite ENI, EWN.
    assert (CAI : ic_avail_in c = zlength inb) by reflexivity.
    assert (CMS : ic_msg c = zs_msg z) by reflexivity.
    rewrite CAI, CMS.
    destruct LX as (LW1 & LW2 & LW3 & LW4 & LW5 & LW6).
    unfold s_entryM. destruct (Z.eqb_spec (is_mode sT) TYPE) as [ET|ET]; cbv iota.
    - (* TYPE -> TYPEDO: every other field kept *)
      destruct (ism_fieldsX sT TYPEDO) as (F1 & F2 & F3 & F4 & F5 & F6). rewrite F1, F2, F3, F4, F5, F6.
      unfold live_modeA, bk_okA.
      unfold HEAD, BAD, SYNC, TYPE, TYPEDO, FLAGS, LENEXT, DIST in *.
      split; [exact LW1|].
      split; [split; [right; destruct LW2 as [(A & [B | [B | B]]) | B]; first [ (clear - A B ET NST; lia) | (clear - B ET NST; lia) | lia ]
                     | destruct WIN as [E | (A & E)]; [left; exact E | right; split; [lia | exact E]]]|].
      split; [lia|].
      split; [destruct LW3 as [A | [(A & [B | [B | B]]) | [A | A]]];
              [left; exact A | first [ (clear - A B ET NST; lia) | (clear - B ET NST; lia) | lia ] | first [ (clear - A B ET NST; lia) | (clear - B ET NST; lia) | lia ] | first [ (clear - A B ET NST; lia) | (clear - B ET NST; lia) | lia ] | right; right; left; exact A | right; right; right; exact A]|].
      split; [lia|]. split; [unfold Z_OK; lia|]. split; [exact MSG|]. split; [exact LW4|].
      split; [split; intros X; lia|].
      intros X. lia.
    - split; [exact LW1|].
      split.
      { split.
        - destruct LW2 as [(A & [B | [B | B]]) | B]; [left; split; [exact A| left; exact B] | left; split; [exact A| right; exact B]
            | exfalso; exact (NST B) | right; exact B].
        - destruct WIN as [E | (A & E)]; [left; exact E | right; split; [lia | exact E]]. }
      split; [unfold live_modeA; exact NST|].
      split.
      { destruct LW3 as [A | [(A & [B | [B | B]]) | [A | A]]].
        - left; exact A.
        - right; left. split; [exact A|]. split; [left; exact B | reflexivity].
        - right; left. split; [exact A|]. split; [right; exact B | reflexivity].
        - exfalso. exact (NST B).
        - right; right; left. exact A.
        - right; right; right. exact A. }
      split; [lia|]. split; [unfold Z_OK; lia|]. split; [exact MSG|]. split; [exact LW4|].
      split; [exact LW5| exact LW6].
  Qed.
End ModelX.
