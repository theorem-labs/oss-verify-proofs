(*                                (                            ;                       assignment,           writer list; AU r2
   = the ASan+UBSan pin, lps         ): D17b/DUAU/Tr2/Zd/ZdParamsA9.v by the 11-15 BOTH ROUTE from the unreplayed       text
   D17b/Both/DUA/Zd/ZdParamsA9.v md5                                  (five-pattern guard OK):                          
              +                , then                +                 (                  ). Dis compare (                 ):
   deflateParams, deflate and slide_hash are EQUAL up to addresses on the AU r2 pin and the 11-15 Both 17b asan-ubsan build.
   port_r4: no WARN / NAME / GONE line. retarget_r5: no image literal (output = port). Hand edits after the port: none. Symbol
   plus offset only. *)
(*            (shared C5               , rules                ):                              ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                 2 border Require(s) re-pointed at the twin's D17b/ texts, 6 line(s) changed; nothing else differs *)
(* BOTH-image text Both/DUA/Zd/ZdParamsA9.v (b5 (                ), seat of             ,           ), handed in in
                         NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a twin by conversion from today's template: Require lines and module paths of bound texts; three of the four are re-made because their templates moved since my stage was cut (               )
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(*              (ASan deflateParams, part 9,           ): the twin side of deflateParams_switch on the ASan
   representation, U's DU/Zd/ZdParamsU shape0 / srep_def_tw / srep_def_sw: [shape0A] the model state's shape from its
   twin's sizes and invariants (ZdDeqResetU.shape_twin's proof on dsizesA / dsk_invA); [srep_defA_tw] a twin at its
   witnesses is srep_defA_hz of the model state; [srep_defA_sw] the switch on the twin represents the switch on the
   model state (ZdDeqParamsU.switch_deqs, ZdParamsModelU.sw_R: ZdRepA's ranges4 / legal / sym are U's word for word).
   r1 (pc-inflate, ZdRepA r1's RDI conjunct,          ): srep_defA_tw takes the model state's dsk_rdi; srep_defA_sw
   takes it, the class-change facts, and             's r17g RDI_PARAMS_SWITCH (copied below as RDI_PSW17A). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate DeflateLz Trees TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateParams DeflateInvHash.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateDeq DeflateDeqCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeqParamsU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdParamsModelU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiStmtU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdHzPswU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
Local Notation ablk3 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr * Z * Z)%type.

(** the model state's shape from its twin's (ZdDeqResetU.shape_twin, on ZdRepA's sizes and invariants) *)
Lemma shape0A : forall X Y S p, DEQs X Y -> ZdRepA.dsizesA Y -> ZdRepA.dsk_invA Y S p -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdDeqParamsU.dshape0 X.
Proof.
  intros X Y S p DQ SZ IV.
  pose proof (proj1 DQ) as DR.
  pose proof (proj1 DR) as C. unfold dcoreq in C. injection C; intros.
  destruct DR as (_ & _ & _ & (Lw & Lp & Lh & _) & _).
  destruct SZ as (Wb & Hb & Ws & _ & Hs & _ & _ & _ & Wsz & _ & Pl & Hl & _ & _).
  destruct IV as (_ & _ & _ & _ & _ & _ & Ss & _ & Sl & _).
  assert (P9 : 2 ^ 9 <= 2 ^ ds_w_bits Y <= 2 ^ 15) by (split; apply Z.pow_le_mono_r; lia).
  assert (P8 : 2 ^ 8 <= 2 ^ ds_hash_bits Y) by (apply Z.pow_le_mono_r; lia).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdDeqParamsU.dshape0.
  repeat split; try lia.
Qed.

(** THE FLIP (s2b's way (B), board       ;                  , the twin of s2b's                 edition         ):
    DEQs' second conjunct is ZdHzNewU.HZ14, so the level-0 hash on one state is ZdHzPswU.HZ1v (through the pending
    slide) and the switch's RDI row is ZdHzPswU.RDI_PARAMS_SWITCH14, which ZdHzPswU.rdi_params_switch14 PROVES. The
    two names of this text stay, as these two rows, so the texts that pass RDI_PSW17A on keep their bytes; a closing
    text discharges it with `exact ZdHzPswU.rdi_params_switch14`.
    (Before the flip: r17g's HZ1 / RDI_PARAMS_SWITCH written out, with hc_inv at strstart + matches * w_size.) *)
Definition HZ1A (ds : deflate_state) : Prop := ZdHzPswU.HZ1v ds.
Definition RDI_PSW17A : Prop := ZdHzPswU.RDI_PARAMS_SWITCH14.

(** HZ1v is the first clause of DEQs' HZ14 *)
Lemma hz1_deqA : forall X Y, DEQs X Y -> HZ1A X.
Proof. intros X Y (_ & HZ & _). exact (ZdHzPswU.hz1v_of_hz14 X Y HZ). Qed.

(** the switch row's level-0 premise (the flipped ZdDeqParamsU.switch_deqs; s2b's ZdParamsU.sw_look0): leaving
    level 0 changes the compress function, so the call's own guard gives lookahead = 0; no new premise reaches a
    statement *)
Lemma sw_look0A : forall X nl st,
  ((negb (st =? ds_strategy X) || negb (DeflateParams.cfg_func nl =? DeflateParams.cfg_func (ds_level X))) = true ->
     ds_strstart X = ds_block_start X /\ ds_lookahead X = 0 /\ (nl = 0 -> ds_sym_next X = 0)) ->
  ds_level X = 0 -> ds_level X <> nl -> ds_lookahead X = 0.
Proof.
  intros X nl st CC L0 NE.
  refine (proj1 (proj2 (CC _))). apply orb_true_iff. right. apply negb_true_iff, Z.eqb_neq.
  rewrite L0 in NE |- *. change (DeflateParams.cfg_func 0) with 0. unfold DeflateParams.cfg_func.
  destruct (Z.eqb_spec nl 0) as [E|E]; [congruence|]. destruct (nl <=? 3); discriminate.
Qed.

(** a twin at its witnesses: srep_defA_hz of the model state *)
Lemma srep_defA_tw : forall za zf hdr (m : mem) (L : N -> option ablk3) HA pv zz X Y S p gh, DEQs X Y ->
  ZdRepA.dsk_ranges4A X /\ ZdRepA.dsk_legalA X /\ ZdRepA.dsk_symA X -> ZdRdiDefU.dsk_rdi X zz ->
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv zz Y S p gh -> ZdRepA.srep_defA_hz za zf hdr m L HA pv zz X.
Proof.
  intros za zf hdr m L HA pv zz X Y S p gh DQ (R1 & R2 & R3) RD SAt. exists Y. split; [exact DQ|].
  split; [exists S, p, gh; exact SAt|]. split; [exact R1|]. split; [exact R2|]. split; [exact R3 | exact RD].
Qed.

(** the switch on the twin represents the switch on the model state *)
Lemma srep_defA_sw : forall (RDI_PSW : RDI_PSW17A) za zf hdr (m : mem) (L : N -> option ablk3) HA pv zz X Y S p gh nl st,
  DEQs X Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdDeqParamsU.dshape0 X -> ZdRepA.dsk_ranges4A X /\ ZdRepA.dsk_legalA X /\ ZdRepA.dsk_symA X ->
  0 <= nl <= 9 -> 0 <= st <= 4 -> ZdRdiDefU.dsk_rdi X zz ->
  ((negb (st =? ds_strategy X) || negb (DeflateParams.cfg_func nl =? DeflateParams.cfg_func (ds_level X))) = true ->
     ds_strstart X = ds_block_start X /\ ds_lookahead X = 0 /\ (nl = 0 -> ds_sym_next X = 0)) ->
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv zz (DeflateParams.deflateParams_switch Y nl st) S p gh ->
  ZdRepA.srep_defA_hz za zf hdr m L HA pv zz (DeflateParams.deflateParams_switch X nl st).
Proof.
  intros RDI_PSW za zf hdr m L HA pv zz X Y S p gh nl st DQ SH R NLR STR RD CC SAt.
  exact (srep_defA_tw za zf hdr m L HA pv zz _ _ S p gh (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdDeqParamsU.switch_deqs X Y nl st DQ SH (sw_look0A X nl st CC))
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdParamsModelU.sw_R X nl st R NLR STR)
           (RDI_PSW X zz nl st R RD (hz1_deqA X Y DQ) NLR ltac:(unfold Z_FIXED; lia) CC) SAt).
Qed.
