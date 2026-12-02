(* U twin of               (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* R2W twin of              (md5                                 ), pc-inflate           , I4a; module paths only *)
(* g-residue            (I4a 15 -> WB, for pc-inflate;           s2): QH_of_pinv / QH_of_pinv_T give QH D from JR D and
   UB.R2W.ZWinD.MOK D u (MATCH's offset bound, which was the format's 32768); QH_of_pinv_T is stated as UB.R2W.ZTW.T_QHw
   (pc-inflate's        split). *)
(** * R2.ZBridge — Z1 piece (1): the bridge from        's pinv to layer 2's QH and layer 3's PRE (       ,           ;
                Z1 split; pc-inflate's        spec with its amendments 3 (GZ, JR = the window clause) and its       
      answer (PHC y,        's        fit item), word for word)

    - [PRE_of_pinv]: one run's pinv and GZ give every arm's restart precondition.
    - [QH_of_pinv]: two runs' pinv, RelH, JR, PHC y and GZ on both runs give the per-mode facts of layer 2.
    JR / GZ / PHC are pc-inflate's frozen texts in R2/ZS2Defs (b6109769) and R2/ZS2Defs4 (000a5e94). NEW. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inftrees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvTab.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistDisp.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2W Require Import ZS2Defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHist.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRestart6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs4.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistCL.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistLL.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistLM.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistLX.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistYG.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistWG.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZWinD.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZTW.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRestart2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRestart3.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRestart4.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRestart5.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRestartH.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZCodeLens.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistTG.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistCK.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistHD.
Import ListNotations.
Local Open Scope Z_scope.

(** [JR], [GZ] (R2/ZS2Defs) and [PHC] (R2/ZS2Defs4) are pc-inflate's frozen texts (amendments 3 and the        answer). *)
Local Ltac mode_ne := let E := fresh in intros E;
  unfold HEAD, FLAGS, TIME, OS, EXLEN, EXTRA, NAME, COMMENT, HCRC, DICTID, DICT, TYPE, TYPEDO, STORED, COPY_, COPY,
         TABLE, LENLENS, CODELENS, LEN_, LEN, LENEXT, DIST, DISTEXT, MATCH, LIT, CHECK, LENGTH, DONE, BAD, MEM, SYNC in E;
  discriminate E.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma tabs_of_tables_ok : forall s, tables_ok s = true ->
  (exists ext, tab_ok LENS (fun i => cat (is_codes s) (is_lencode s) i) (is_lenbits s) ext = true)
  /\ (exists ext, tab_ok DISTS (fun i => cat (is_codes s) (is_distcode s) i) (is_distbits s) ext = true).
Proof.
  intros s H. unfold tables_ok in H.
  destruct (tables_ok_cases _ _ _ _ _ _ H) as [(_ & _ & _ & _ & T1 & T2)|(o2 & _ & _ & _ & _ & T1 & T2)].
  - split; [exists 512; exact T1| exists 32; exact T2].
  - split; [exists o2; exact T1| exists (is_next s - o2); exact T2].
Qed.

(** the SRNGq ranges the bridge reads (by position: tauto on the 35-conjunct record runs away) *)
Lemma SRNGq_facts : forall s, SRNGq s ->
  0 <= is_whave s < 2 ^ 32 /\ 0 <= is_wnext s < 2 ^ 32 /\ 0 <= is_length s < 2 ^ 32 /\ 0 <= is_offset s < 2 ^ 32
  /\ is_sane s = 1.
Proof.
  intros s H.
  destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & WH & WN & _ & _ & LEN & OFF & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SANE & _).
  split; [exact WH|]. split; [exact WN|]. split; [exact LEN|]. split; [exact OFF| exact SANE].
Qed.

Lemma pow2_shiftl1 : forall e, 0 <= e -> Z.shiftl 1 e = 2 ^ e.
Proof. intros e He. rewrite Z.shiftl_1_l. reflexivity. Qed.

Theorem PRE_of_pinv : forall NI NO WN TOT0 w,
  0 <= NO < 2 ^ 64 -> 0 <= NI < rt_bud -> pinv NI NO WN TOT0 w -> GZ w ->
  UB.R2.ZRestart6.PRE w.
Proof.
  intros NI NO WN TOT0 [s c r] HNO HNI (_ & LR & SI & XI & BI & CI & WC) G. unfold GZ in G. cbv zeta in G.
  cbn [w_s w_c w_r] in *. destruct G as (_ & HW & ND1 & ND2 & _).
  apply LRNGq_iff in LR. destruct LR as (SR & CV & RV & WV & CR).
  destruct RV as (RN & RH & RNH & RP & RL & RPL & RI & ROL & ROP & RB & RHD).
  destruct CV as (CIL & COL & CNI & CAI & CNAI & CNO & CAO & CNAO & CIB & COB & CTI & CTO & CAD & CDT).
  destruct (SRNGq_facts s SR) as (_ & _ & LEN & _ & _).
  pose proof SI as (SW1 & SW2 & (AL & AW & AC) & STB & SLL & SCL & SLE & SD & SDE & SM & SCP & STR & SCR).
  destruct RHD as [HLD _].
  clear SR WV CR XI BI CI WC CIL COL CNI CAI CNAI CNO CAO CNAO COB CTI CTO CAD CDT STR SD SM SCP.
  unfold UB.R2.ZRestart6.PRE. cbn [w_s w_c w_r].
  split; [lia|].
  split. { unfold UB.R2.ZRestartH.InB. cbn [w_s w_c w_r]. intros i Hi. apply CIB. lia. }
  split; [exact ND1|]. split; [exact ND2|].
  split; [intros _ _; exact LEN|].
  split; [intros _; exact HW|].
  split. { intros M. destruct (SDE M) as (_ & _ & E & _). exact E. }
  split. { intros M. unfold UB.R2.ZRestart3.PD, UB.R2.ZRestart2.BitsOK. cbn [w_s w_c w_r]. split; [lia|]. split; [exact HLD|].
           apply (proj2 (tabs_of_tables_ok s (STB ltac:(rewrite M; reflexivity)))). }
  split. { intros M. unfold UB.R2.ZRestart3.PLE, UB.R2.ZRestart3.PD, UB.R2.ZRestart2.BitsOK. cbn [w_s w_c w_r].
           split; [split; [lia| split; [exact HLD| apply (proj2 (tabs_of_tables_ok s (STB ltac:(rewrite M; reflexivity))))]]|].
           destruct (SLE M) as (_ & E & _). exact E. }
  split. { intros M. assert (CL : codes_live (is_mode s) = true) by (destruct M as [M|M]; rewrite M; reflexivity).
           pose proof (tabs_of_tables_ok s (STB CL)) as [T1 T2].
           unfold UB.R2.ZRestart3.PL, UB.R2.ZRestart3.PD, UB.R2.ZRestart2.BitsOK. cbn [w_s w_c w_r].
           split; [split; [lia| split; [exact HLD| exact T2]]| exact T1]. }
  split. { intros M. destruct (SCL M) as (N1 & N2 & H1 & CT & LB).
           pose proof (SCR M) as CR'. unfold ctab_ok in CT. destruct (ctab_ok_cases _ _ _ _ CT) as (E0 & _ & T).
           unfold UB.R2.ZRestart4.PCA, UB.R2.ZRestart4.PCB, UB.R2.ZCodeLens.CLI. cbn [w_s w_c w_r].
           split; [split; [lia| split; [exact HLD| split; [exact E0| split; [exists (is_next s); exact T| ]]]]|].
           - unfold ctab_rep in CR'. rewrite E0 in CR'. exact CR'.
           - split; [split; [lia| split; [lia| split; [lia| split; [exact AL| exact LB]]]]| split; [exact AC| exact AW]]. }
  split. { intros M. destruct (SLL M) as (N1 & N2 & N3 & H1 & LB).
           unfold UB.R2.ZRestart5.PLL, UB.R2.ZRestart5.LL. cbn [w_s w_c w_r].
           split; [split; [lia| split; [exact HLD| split; [lia| split; [lia| split; [exact AL| exact LB]]]]]|].
           split; [lia|]. split; [lia|]. split; [exact AC| exact AW]. }
  intros M. unfold UB.R2.ZRestart5.PT. cbn [w_s w_c w_r]. split; [lia|]. split; [exact HLD|]. split; [exact AL|]. split; [exact AC| exact AW].
Qed.

Theorem QH_of_pinv : forall D NIy NOy WNy TOTy NIu NOu WNu TOTu a b y u,
  0 <= NOy < 2 ^ 64 -> 0 <= NOu < 2 ^ 64 -> 0 <= NIy < rt_bud -> 0 <= NIu < rt_bud ->
  pinv NIy NOy WNy TOTy y -> pinv NIu NOu WNu TOTu u -> RelH a b y u -> JR D a b y u -> PHC y -> GZ y -> GZ u ->
  UB.R2W.ZWinD.MOK D u -> is_mode (w_s y) <> LENGTH -> is_mode (w_s y) <> DICTID -> is_mode (w_s y) <> DICT ->
  QH D a b y u.
Proof.
  intros D NIy NOy WNy TOTy NIu NOu WNu TOTu a b y u HNOy HNOu HNIy HNIu PY PU R J PC GY GU MK NL ND1 ND2.
  unfold GZ in GY, GU. cbv zeta in GY, GU. destruct GY as (_ & WRy & _ & _ & FLy). clear GU.
  unfold JR in J. rename J into J1. unfold PHC in PC.
  pose proof (rh_s _ _ _ _ R) as RS. pose proof (rh_b _ _ _ _ R) as RB.
  destruct y as [sy cy ry], u as [su cu ru].
  destruct PY as (_ & LRy & SIy & XIy & BIy & CIy & WCy). destruct PU as (_ & LRu & SIu & XIu & BIu & CIu & WCu).
  cbn [w_s w_c w_r] in *.
  apply LRNGq_iff in LRy. destruct LRy as (SRy & CVy & RVy & WVy & CRy).
  apply LRNGq_iff in LRu. destruct LRu as (SRu & CVu & RVu & WVu & CRu).
  destruct RVy as (RNy & RHy & RNHy & RPy & RLy & RPLy & RIy & ROLy & ROPy & RBy & RHDy).
  destruct RVu as (RNu & RHu & RNHu & RPu & RLu & RPLu & RIu & ROLu & ROPu & RBu & RHDu).
  destruct CVy as (CILy & COLy & _).
  destruct CVu as (CILu & COLu & CNIu & CAIu & CNAIu & CNOu & CAOu & CNAOu & CIBu & COBu & _).
  assert (Em : is_mode sy = is_mode su) by (rewrite RS; reflexivity).
  (* I4a: MATCH's offset bound comes from MOK on u (RelH keeps the offset) *)
  assert (MO : is_mode sy = MATCH -> is_offset sy <= D).
  { intros M. unfold UB.R2W.ZWinD.MOK in MK. cbn [w_s] in MK.
    assert (Eo : is_offset sy = is_offset su) by (rewrite RS; reflexivity).
    rewrite Eo. apply MK. rewrite <- Em. exact M. }
  destruct (SRNGq_facts sy SRy) as (WHY & WNY & LEN & OFF & SANE).
  destruct (SRNGq_facts su SRu) as (WHU & WNU & _ & _ & _).
  clear SRy SRu WVy WVu CRy CRu BIy BIu WCy WCu CIy SIu RHDy RHDu.
  pose proof SIy as (SW1 & SW2 & (AL & AW & AC) & STB & SLL & SCL & SLE & SD & SDE & SM & SCP & STR & SCR).
  (* lia runs on small contexts only: the invariants' disjunctions make it split exponentially *)
  assert (OLP0 : is_mode sy < CHECK -> ir_out ry - ir_left ry = ir_put ry).
  { intros M. destruct XIy as (_ & _ & [X|[X Y]]); cbn [w_s w_c w_r] in *; [exact X|]. exfalso. clear - rtbud_ge__ M Y. lia. }
  assert (OUY : ir_out ry < 2 ^ 64) by (clear - rtbud_ge__ ROLy HNOy; lia).
  assert (OUU : ir_out ru < 2 ^ 64) by (clear - rtbud_ge__ ROLu HNOu; lia).
  assert (PUY : ir_put ry + ir_left ry <= arr_len (ic_outbuf cy)) by (clear - rtbud_ge__ COLy RPLy; lia).
  assert (PUU : ir_put ru < 2 ^ 64) by (clear - rtbud_ge__ RPLu RLu HNOu; lia).
  assert (SN0 : is_sane sy <> 0) by (rewrite SANE; discriminate).
  assert (ROOM : is_mode sy < CHECK -> UB.R2W.ZHistCL.RoomG D a b (mkW sy cy ry) (mkW su cu ru)).
  { intros M. unfold UB.R2W.ZHistCL.RoomG. cbn [w_s w_c w_r].
    split; [exact J1|]. split; [exact SN0|]. split; [exact RLy|]. split; [exact (OLP0 M)|]. split; [exact RPy|]. split; [exact OUY|].
    split; [exact WNY|]. split; [exact WHY|]. split; [exact PUY|]. split; [exact OUU|]. split; [exact WNU|]. split; [exact WHU|].
    exact PUU. }
  assert (B0 : is_mode su <= DICT -> b = 0).
  { intros M. pose proof CIu as (_ & CO & _). cbn [w_s w_c w_r] in CO. specialize (CO M).
    destruct XIu as (_ & _ & [X|[X Y]]); cbn [w_s w_c w_r] in *.
    - clear - rtbud_ge__ CO X RB. lia.
    - exfalso. clear - rtbud_ge__ M Y. unfold CHECK, DICT in *. lia. }
  clear XIu XIy CIu R.
  assert (TABS : codes_live (is_mode sy) = true ->
                 (exists ext, tab_ok LENS (fun i => cat (is_codes sy) (is_lencode sy) i) (is_lenbits sy) ext = true)
                 /\ (exists ext, tab_ok DISTS (fun i => cat (is_codes sy) (is_distcode sy) i) (is_distbits sy) ext = true))
    by (intros CL; exact (tabs_of_tables_ok sy (STB CL))).
  assert (LT : forall X, is_mode sy = X -> X < CHECK -> is_mode sy < CHECK) by (intros X E H; rewrite E; exact H).
  unfold QH. cbv zeta. cbn [w_s w_c w_r].
  split. { intros M. apply B0. rewrite <- Em.
           destruct M as [M|[M|[M|[M|[M|[M|[M|M]]]]]]]; rewrite M; apply Z.leb_le; reflexivity. }
  split. { intros M. unfold UB.R2.ZHistHD.PE. cbn [w_s w_c w_r].
           split; [apply B0; rewrite <- Em, M; apply Z.leb_le; reflexivity|].
           intros _. exact (proj1 LEN). }
  split; [split; [exact ND1| exact ND2]|].
  split; [intros _; exact (proj1 LEN)|].
  split. { intros M. pose proof (ROOM (LT _ M ltac:(apply Z.ltb_lt; reflexivity))) as RM.
           unfold UB.R2W.ZHistLL.QTB, UB.R2W.ZHistLL.QT0. cbn [w_s w_c w_r].
           split; [exact M|]. split; [exact AL|]. split; [exact AC|]. split; [exact AW| exact RM]. }
  split. { intros M. pose proof (ROOM (LT _ M ltac:(apply Z.ltb_lt; reflexivity))) as RM.
           destruct (SLL M) as (N1 & N2 & N3 & H1 & LB). unfold UB.R2W.ZHistLL.QLL. cbn [w_s w_c w_r].
           split; [exact M|]. split; [exact N1|]. split; [exact N2|]. split; [exact AL|]. split; [exact AC|]. split; [exact AW| exact RM]. }
  split. { intros M. pose proof (ROOM (LT _ M ltac:(apply Z.ltb_lt; reflexivity))) as RM.
           destruct (SCL M) as (N1 & N2 & H1 & CT & LB). unfold UB.R2W.ZHistCL.QCL, UB.R2.ZCodeLens.CLI. cbn [w_s w_c w_r].
           split; [exact M|]. split; [split; [exact N1| split; [exact N2| split; [exact H1| split; [exact AL| exact LB]]]]|].
           split; [exact AC|]. split; [exact AW| exact RM]. }
  split. { intros M. pose proof (ROOM (LT _ M ltac:(apply Z.ltb_lt; reflexivity))) as RM.
           destruct (TABS ltac:(rewrite M; reflexivity)) as [T1 T2]. unfold QLEN_. cbn [w_s w_c w_r].
           split; [exact M|]. split; [exact T1|]. split; [exact T2| exact RM]. }
  split. { intros M. pose proof (ROOM (LT _ M ltac:(apply Z.ltb_lt; reflexivity))) as RM.
           destruct RM as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13). cbn [w_s w_c w_r] in *.
           destruct (TABS ltac:(rewrite M; reflexivity)) as [T1 T2]. unfold UB.R2W.ZHistLM.QLENG. cbv zeta. cbn [w_s w_c w_r].
           repeat (split; [eassumption|]). eassumption. }
  split. { intros M. pose proof (ROOM (LT _ M ltac:(apply Z.ltb_lt; reflexivity))) as RM.
           destruct RM as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13). cbn [w_s w_c w_r] in *.
           destruct (TABS ltac:(rewrite M; reflexivity)) as [T1 T2]. destruct (SLE M) as (L1 & E1 & L2).
           rewrite pow2_shiftl1 in L2 by (clear - rtbud_ge__ E1; lia).
           unfold UB.R2W.ZHistLX.QLENEXTG. cbv zeta. cbn [w_s w_c w_r].
           split; [exact M|]. split; [exact T2|]. split; [exact L1|]. split; [exact E1|]. split; [exact L2|].
           repeat (split; [eassumption|]). eassumption. }
  split. { intros M. pose proof (ROOM (LT _ M ltac:(apply Z.ltb_lt; reflexivity))) as RM.
           destruct RM as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13). cbn [w_s w_c w_r] in *.
           destruct (TABS ltac:(rewrite M; reflexivity)) as [T1 T2]. pose proof (SD M) as L1.
           unfold UB.R2W.ZHistYG.QDISTG. cbv zeta. cbn [w_s w_c w_r].
           split; [exact M|]. split; [exact T2|]. split; [exact R1|]. split; [exact R2|]. split; [clear - rtbud_ge__ L1 LEN; lia|].
           repeat (split; [eassumption|]). eassumption. }
  split. { intros M. pose proof (ROOM (LT _ M ltac:(apply Z.ltb_lt; reflexivity))) as RM.
           destruct RM as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13). cbn [w_s w_c w_r] in *.
           destruct (SDE M) as (L1 & O1 & E1 & O2). rewrite pow2_shiftl1 in O2 by (clear - rtbud_ge__ E1; lia).
           unfold UB.R2W.ZHistWG.QDXG. cbv zeta. cbn [w_s w_c w_r].
           split; [exact M|]. split; [exact O1|]. split; [exact E1|]. split; [exact O2|]. split; [exact R1|]. split; [exact R2|].
           split; [clear - rtbud_ge__ L1 LEN; lia|]. repeat (split; [eassumption|]). eassumption. }
  split. { intros M. pose proof (ROOM (LT _ M ltac:(apply Z.ltb_lt; reflexivity))) as RM.
           destruct RM as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13). cbn [w_s w_c w_r] in *.
           destruct (SM M) as (L1 & O1).
           unfold UB.R2.ZHistTG.GOk. cbv zeta. cbn [w_s w_c w_r].
           split; [exact M|]. split; [clear - rtbud_ge__ O1 OFF; lia|].
           pose proof (MO M) as MO1.
           split; [destruct R1 as [R1|R1]; [left; clear - rtbud_ge__ MO1 R1; lia| right; exact R1]|]. split; [exact R2|].
           split; [clear - rtbud_ge__ L1 LEN; lia|]. repeat (split; [eassumption|]). eassumption. }
  split. { intros M. unfold UB.R2.ZHistCK.PCK. cbn [w_s w_c w_r].
           split; [exact WRy|]. split; [exact (PC M)|]. split; [exact PUU|].
           split; [right; apply FLy; rewrite M; mode_ne|].
           intros i Hi. apply COBu. clear - rtbud_ge__ Hi RB RPLu RLu. lia. }
  exact NL.
Qed.

(** (1c) The same state with more input and room keeps pinv at the bigger sizes. The premises [NIb = NIs + dI] and
    [NOb = NOs + dO] are NEW against the        text (                         ): LRNGq's register clauses need them. *)
Theorem pinv_more : forall NIs NOs WN TOT0 NIb NOb dI dO V W,
  0 <= NIb < rt_bud -> 0 <= NOb < 2 ^ 64 ->
  pinv NIs NOs WN TOT0 V -> More dI dO V W -> NIb = NIs + dI -> NOb = NOs + dO ->
  arr_len (ic_input (w_c W)) = NIb -> arr_len (ic_outbuf (w_c W)) = NOb ->
  ic_next_in (w_c W) + ic_avail_in (w_c W) = NIb -> ic_next_out (w_c W) + ic_avail_out (w_c W) = NOb ->
  ic_next_in (w_c W) = ic_next_in (w_c V) -> ic_next_out (w_c W) = ic_next_out (w_c V) ->
  (forall i, 0 <= i < NIb -> 0 <= arr_get (ic_input (w_c W)) i < 256) ->
  (forall i, 0 <= i < NOb -> 0 <= arr_get (ic_outbuf (w_c W)) i < 256) ->
  pinv NIb NOb WN TOT0 W.
Proof.
  intros NIs NOs WN TOT0 NIb NOb dI dO [sv cv rv] [sw cw rw] HNI HNO PV M EI EO LI LO NAI NAO ENI ENO IB OB.
  more_open M. cbn [w_s w_c w_r] in *. subst sw.
  destruct PV as (RNG & LR & SI & XI & BI & CI & WC).
  apply LRNGq_iff in LR. destruct LR as (SR & CV & RV & WV & CR).
  destruct CV as (CIL & COL & CNI & CAI & CNAI & CNO & CAO & CNAO & CIB & COB & CTI & CTO & CAD & CDT).
  destruct RV as (RN & RH & RNH & RP & RL & RPL & RI & ROL & ROP & RB & RHD).
  split; [clear - rtbud_ge__ HNI HNO; lia|].
  split.
  { apply LRNGq_mk; [exact SR| | | exact WV| ].
    - unfold CINV. rewrite Hti, Hto, Had, Hdt.
      split; [exact LI|]. split; [exact LO|].
      split; [clear - rtbud_ge__ ENI CNI; lia|]. split; [clear - rtbud_ge__ ENI NAI CNAI CAI EI HdI; lia|]. split; [exact NAI|].
      split; [clear - rtbud_ge__ ENO CNO; lia|]. split; [clear - rtbud_ge__ ENO NAO CNAO CAO EO HdO; lia|]. split; [exact NAO|].
      split; [exact IB|]. split; [exact OB|].
      split; [exact CTI|]. split; [exact CTO|]. split; [exact CAD| exact CDT].
    - unfold RINV. rewrite Hnx, Hhv, Hpt, Hlf, Hhd, Hbt, Hin, Hou.
      split; [exact RN|]. split; [clear - rtbud_ge__ RH HdI; lia|]. split; [clear - rtbud_ge__ RNH EI; lia|].
      split; [exact RP|]. split; [clear - rtbud_ge__ RL HdO; lia|]. split; [clear - rtbud_ge__ RPL EO; lia|].
      split; [clear - rtbud_ge__ RI EI; lia|]. split; [clear - rtbud_ge__ ROL EO HdO; lia|]. split; [clear - rtbud_ge__ ROP; lia|].
      split; [exact RB| exact RHD].
    - unfold CROSS. rewrite Hto, Hou, Hlf, Hpt.
      replace (ir_out rv + dO - (ir_left rv + dO)) with (ir_out rv - ir_left rv) by (clear; lia). exact CR. }
  split; [exact SI|].
  split.
  { unfold xinv in *. cbn [w_s w_c w_r] in *. rewrite Hrt, ENO, Hpt, Hou, Hlf.
    destruct XI as (X1 & X2 & X3). split; [exact X1|]. split; [exact X2|].
    destruct X3 as [X3|[X3 X4]]; [left; clear - rtbud_ge__ X3; lia| right; split; [clear - rtbud_ge__ X3; lia| exact X4]]. }
  split.
  { unfold binv in *. cbn [w_s w_c w_r] in *. rewrite Hhd, Hbt. exact BI. }
  split.
  { unfold cinv in *. cbn [w_s w_c w_r] in *. rewrite ENO, Hpt, Hhd, Hbt, Hou, Hlf, Hhv.
    destruct CI as (C1 & C2 & C3 & C4 & C5 & C6).
    split; [exact C1|].
    split; [intros M; specialize (C2 M); clear - rtbud_ge__ C2; lia|].
    split; [intros M; destruct (C3 M) as (D1 & D2 & D3 & D4); split; [exact D1|]; split; [exact D2|]; split; [exact D3| clear - rtbud_ge__ D4; lia]|].
    split; [intros N; apply C4; clear - rtbud_ge__ N; lia|].
    split; [clear - rtbud_ge__ C5 ENI NAI CNAI EI; lia| clear - rtbud_ge__ C6 ENO NAO CNAO EO; lia]. }
  exact WC.
Qed.

(** pc-inflate's T_QHw (R2W/ZTW, I4a        split), stated as the target itself: the ranges come from pinv, the
    dictionary modes from GZ y, MATCH's offset bound from MOK D u. *)
Theorem QH_of_pinv_T : UB.R2W.ZTW.T_QHw.
Proof.
  unfold UB.R2W.ZTW.T_QHw. intros D NIy NOy WNy TOTy NIu NOu WNu TOTu a b y u Py Pu R J C Gy Gu MK ML.
  pose proof Py as ((Ry1 & Ry2) & _). pose proof Pu as ((Ru1 & Ru2) & _).
  pose proof Gy as G. unfold GZ in G. cbv zeta in G. destruct G as (_ & _ & D1 & D2 & _).
  exact (QH_of_pinv D NIy NOy WNy TOTy NIu NOu WNu TOTu a b y u Ry2 Ru2 Ry1 Ru1 Py Pu R J C Gy Gu MK ML D1 D2).
Qed.

End RtBudS.
