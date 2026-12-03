(* unit-d            (ZC on ASan, W1 loop kit 1): the stream's representation across compress2's own cursor writes.
   compress2 writes only next_in / avail_in ([pv, pv + 12)) and next_out / avail_out ([pv + 24, pv + 36)) of its
   z_stream; zsrepA holds those four fields existentially, the state block and its arrays lie apart from the whole
   z_stream (dsk_apartA), and the shadow band is not written. So srep_defA_hz carries over, with the new cursors
   (ZdDeflRepA.zs_cursorsA). The proof follows        's ZdSetDictA6.srep_keepA. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import DSLayout ZSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a DS6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA ZdDeflRepA ZdSetDictA2 ZdSetDictA3 ZdSetDictA6.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).

(** the cursor zone: [pv, pv + 12) and [pv + 24, pv + 36) *)
Definition curz (pv : Z) (iv : Z * Z) : Prop :=
  (pv <= fst iv /\ snd iv <= pv + 12) \/ (pv + 24 <= fst iv /\ snd iv <= pv + 36).

Lemma disj_curs : forall W pv a n, Forall (curz pv) W ->
  (a + n <= pv \/ pv + 12 <= a) -> (a + n <= pv + 24 \/ pv + 36 <= a) -> disjoint_from W a n.
Proof.
  induction W as [|[lo hi] W IH]; intros pv a n H H1 H2; cbn [disjoint_from]; [exact I|].
  inversion H as [|? ? Hiv HW]; subst. unfold curz in Hiv. cbn [fst snd] in Hiv.
  split; [lia| exact (IH pv a n HW H1 H2)].
Qed.

Lemma disj_curz_apart : forall W pv a n, Forall (curz pv) W -> (pv + 112 <= a \/ a + n <= pv) -> disjoint_from W a n.
Proof. intros W pv a n H H1. apply (disj_curs W pv a n H); lia. Qed.

(** the z_stream's fields across cursor writes *)
Lemma zsrepA_cursA : forall mok za zf (m m' : mem) pv S z W ni ai no ao,
  ZRepA.zsrepA mok za zf m pv S z -> munch W m m' -> wmono psegs m m' -> Forall (curz pv) W ->
  ZdDeflRepA.zs_cursorsA m' pv ni ai no ao -> ZRepA.zsrepA mok za zf m' pv S z.
Proof.
  intros mok za zf m m' pv S z W ni ai no ao ZS MU WM HW (N1 & N2 & N3 & N4). unfold ZRepA.zsrepA in *.
  destruct ZS as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & (ma & Ema & C9) & (ni0 & ai0 & no0 & ao0 & rs & D1 & D2 & D3 & D4 & D5)
                  & R).
  assert (T : forall off cs, rw_cells psegs m (pv + off) cs ->
                (pv + off + Z.of_nat (cells_size cs) <= pv \/ pv + 12 <= pv + off) ->
                (pv + off + Z.of_nat (cells_size cs) <= pv + 24 \/ pv + 36 <= pv + off) ->
                rw_cells psegs m' (pv + off) cs).
  { intros off cs H O1 O2. eapply rw_cells_transport; [exact H | exact MU | exact WM |].
    exact (disj_curs W pv _ _ HW O1 O2). }
  split; [apply T; [exact C1| cbn; lia| cbn; lia]|].
  split; [apply T; [exact C2| cbn; lia| cbn; lia]|].
  split; [apply T; [exact C3| cbn; lia| cbn; lia]|].
  split; [apply T; [exact C4| cbn; lia| cbn; lia]|].
  split; [apply T; [exact C5| cbn; lia| cbn; lia]|].
  split; [apply T; [exact C6| cbn; lia| cbn; lia]|].
  split; [apply T; [exact C7| cbn; lia| cbn; lia]|].
  split; [apply T; [exact C8| cbn; lia| cbn; lia]|].
  split; [exists ma; split; [exact Ema| apply T; [exact C9| cbn; lia| cbn; lia]]|].
  split; [| exact R].
  exists (Z_to_bv 64 ni), (Z_to_bv 64 ai), (Z_to_bv 64 no), (Z_to_bv 64 ao), rs.
  split; [exact N1|]. split; [exact N2|]. split; [exact N3|]. split; [exact N4|].
  apply T; [exact D5| cbn; lia| cbn; lia].
Qed.

(** a write set apart from a range, interval by interval *)
Definition iv_apart (lo hi : Z) (iv : Z * Z) : Prop := snd iv <= lo \/ hi <= fst iv.

Lemma disj_of_apart : forall W lo hi a n, Forall (iv_apart lo hi) W -> lo <= a -> a + n <= hi -> disjoint_from W a n.
Proof.
  induction W as [|[l h] W IH]; intros lo hi a n H H1 H2; cbn [disjoint_from]; [exact I|].
  inversion H as [|? ? Hiv HW]; subst. unfold iv_apart in Hiv. cbn [fst snd] in Hiv.
  split; [lia| exact (IH lo hi a n HW H1 H2)].
Qed.

(** srep_defA_hz across a write set apart from the z_stream, from every block of the stream's table and from the
    shadow band (       's ZdSetDictA6.srep_keepA, at the table's blocks) *)
Lemma srep_keepBL : forall za zf hdr (m m' : mem) L HA pv z ds W,
  ZdRepA.srep_defA_hz za zf hdr m L HA pv z ds -> 0 <= hdr -> munch W m m' -> wmono psegs m m' ->
  Forall (iv_apart pv (pv + 112)) W ->
  (forall b blk, L b = Some blk -> Forall (iv_apart (snd (fst blk)) (snd (fst blk) + snd blk)) W) ->
  (forall x, SHB <= x < HIGHMEM_LO -> outside W x) ->
  ZdRepA.srep_defA_hz za zf hdr m' L HA pv z ds.
Proof.
  intros za zf hdr m m' L HA pv z ds W (ds' & DEQ & (S & p & gh & SA) & R4 & LG & SY) H0 MU WM HV HL HB.
  exists ds'. split; [exact DEQ|]. split; [| exact (conj R4 (conj LG SY))]. exists S, p, gh.
  pose proof SA as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BLK & WR & AP & DI & SL).
  destruct BLK as ((b1 & E1 & P1 & Q1) & (w & Ew & (b2 & E2 & P2 & Q2)) & (pr & Ep & (b3 & E3 & P3 & Q3))
                   & (hh & Eh & (b4 & E4 & P4 & Q4)) & (pb & Eb & (b5 & E5 & P5 & Q5)) & _).
  apply (ZdSetDictA6.srep_keepA za zf hdr m m' L HA pv z ds' S p gh W SA MU WM).
  - exact (disj_of_apart W pv (pv + 112) pv 112 HV ltac:(lia) ltac:(lia)).
  - apply (disj_of_apart W _ _ S 5968 (HL _ _ E1)); unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in Q1; lia.
  - apply (disj_of_apart W _ _ _ _ (HL _ _ E2)); lia.
  - apply (disj_of_apart W _ _ _ _ (HL _ _ E3)); lia.
  - apply (disj_of_apart W _ _ _ _ (HL _ _ E4)); lia.
  - apply (disj_of_apart W _ _ _ _ (HL _ _ E5)); lia.
  - exact (ZdSetDictA2.dsk_shA_munchA m m' W ds' ds' S p SL MU HB DI DZ eq_refl eq_refl eq_refl eq_refl).
Qed.

(** srep_defA_hz across cursor writes *)
Lemma srep_cursA : forall za zf hdr (m m' : mem) L HA pv z ds W ni ai no ao,
  ZdRepA.srep_defA_hz za zf hdr m L HA pv z ds -> munch W m m' -> wmono psegs m m' -> Forall (curz pv) W ->
  amem_rng pv 112 -> ZdDeflRepA.zs_cursorsA m' pv ni ai no ao -> ZdRepA.srep_defA_hz za zf hdr m' L HA pv z ds.
Proof.
  intros za zf hdr m m' L HA pv z ds W ni ai no ao (ds' & DEQ & (S & p & gh & SA) & R4 & LG & SY) MU WM HW AM CUR.
  exists ds'. split; [exact DEQ|]. split; [| exact (conj R4 (conj LG SY))]. exists S, p, gh.
  pose proof SA as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SL).
  pose proof DI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & S47 & _ & _ & _ & _ & _ & _ & _ & _ & _
                    & _ & HIH & H47 & _ & _ & _ & _ & _ & _ & _ & _ & _).
  unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in S47.
  pose proof AP as (AP0 & _). unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in AP0.
  pose proof (Forall_inv AP0) as AS. pose proof (Forall_inv_tail AP0) as AP1.
  pose proof (Forall_inv AP1) as AW. pose proof (Forall_inv_tail AP1) as AP2.
  pose proof (Forall_inv AP2) as APv. pose proof (Forall_inv_tail AP2) as AP3.
  pose proof (Forall_inv AP3) as AH. pose proof (Forall_inv_tail AP3) as AP4.
  pose proof (Forall_inv AP4) as AB. cbn [fst snd] in AS, AW, APv, AH, AB.
  assert (HB : forall x, SHB <= x < HIGHMEM_LO -> outside W x).
  { intros x Hx. clear - HW AM Hx. unfold amem_rng, SHB, HIGHMEM_LO in *.
    induction W as [|[lo hi] W IH]; cbn [outside]; [exact I|].
    inversion HW as [|? ? Hiv HW']; subst. unfold curz in Hiv. cbn [fst snd] in Hiv.
    split; [lia| exact (IH HW')]. }
  apply (ZdSetDictA3.srep_updA za zf hdr m m' L HA pv z z ds' ds' S p gh W SA MU WM
           (disj_curz_apart W pv _ _ HW AW) (disj_curz_apart W pv _ _ HW APv) (disj_curz_apart W pv _ _ HW AB)
           (ZdSetDictA3.disj_subA W S 5968 (S + 212) 5669 (disj_curz_apart W pv _ _ HW AS) ltac:(lia) ltac:(lia))
           (ZdSetDictA2.dsk_shA_munchA m m' W ds' ds' S p SL MU HB DI DZ eq_refl eq_refl eq_refl eq_refl)
           (zsrepA_cursA _ za zf m m' pv S z W ni ai no ao ZS MU WM HW CUR)).
  1: { unfold DS6a.ds6a_scalars in *.
       exact (ZdSetDictA6.fields_munchA _ W m m' S _ _ 5968 SC DS6a.ds6a_layout_within MU
                (disj_curz_apart W pv _ _ HW AS) ltac:(clear - S0; lia) ltac:(clear - S47; lia)). }
  1: { unfold DS6a.ds6a_headA in *.
       eapply ZdSetDictA3.cells_munchA; [exact HD | exact MU | exact (disj_curz_apart W pv _ _ HW AH) | clear; lia
                                        | clear - HIH; lia | clear - H47; lia]. }
  all: try reflexivity.
  all: try (intros mm H; exact H).
  all: first [exact TL | exact RG | exact DZ | exact BY | exact DI].
Qed.
