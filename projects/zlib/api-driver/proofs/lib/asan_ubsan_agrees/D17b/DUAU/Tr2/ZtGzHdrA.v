(*            (shared C5               , rules                ):                         ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* pc-inflate (the ASan librep instance, lookup laws r0,           ,           item 2): TREP_GZ_HDR_A and TREP_GZ_HDR_FP_A,
   the ASan twins of             's DU/ZtGzHdrU (deflate()'s gzip header states read the header record's struct and its
   three buffers), over ZtRepA's trepA. ROUTE 1 (                   ): trepA does not say that every positive HA key is a
   header id, so each law takes `In id (map fst (zt_heads t))` as a premise; its consumers have it from ztinv (a deflate
   stream's gzhead is 0 or a header id, ZtInvU.DEF_GZHEAD_NUL). Otherwise ZtGzHdrU's text and proofs, with AddrAU. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader DeflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require AddrAUo.   (*           (port fix): the AU struct-offset names o_* live in Tr2/AddrAUo, not AddrAU (port_r4 mapped AddrA.o_ to AddrAU.o_) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ZtRepA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** ZtLawsPfU's hd_split, restated *)
Lemma hd_splitA : forall (l : list (Z * gz_header)) id g', In id (map fst l) ->
  exists pre g0 post, l = pre ++ (id, g0) :: post /\ ~ In id (map fst pre) /\ DslZlib.hd_lookup l id = g0
    /\ DslZlib.hd_update l id g' = pre ++ (id, g') :: post.
Proof.
  induction l as [|[i h] l IH]; intros id g' Hin; [destruct Hin|].
  cbn in Hin |- *. destruct (Z.eqb_spec i id) as [<-|NE].
  - exists [], h, l. split; [reflexivity| split; [intros []| split; reflexivity]].
  - destruct Hin as [E|Hin]; [congruence|].
    destruct (IH id g' Hin) as (pre & g0 & post & E & NI & L & U).
    exists ((i, h) :: pre), g0, post. split; [rewrite E; reflexivity|]. split; [cbn; intros [E'|E']; [congruence| exact (NI E')]|].
    split; [exact L| rewrite U; reflexivity].
Qed.

(** a header buffer field as the header states read it: Z_NULL, or a non-NULL pointer to the field's bytes *)
Definition hdr_bufA (m : mem) (p : Z) (o : option (list Z)) : Prop :=
  match o with
  | None => p = 0
  | Some l => 0 < p /\ p + Z.of_nat (length l) < 2^64 /\ ro_cells psegs m p [zbytesA l] /\ Forall (fun v => 0 <= v < 256) l
  end.

Definition TREP_GZ_HDR_A : Prop :=
  forall m t LA HA id a, trepA m t LA HA -> 0 < id -> In id (map fst (DslZlib.zt_heads t)) -> HA id = Some a ->
    let g := DslZlib.hd_lookup (DslZlib.zt_heads t) id in
    0 < a /\ a mod 8 = 0 /\ a + 2^8 <= 2^64
    /\ exists ex nm cm : Z,
      ro_cells psegs m (a + AddrAUo.o_gz_header__text) [C4 (Z_to_bv 64 (gzh_text g))]
      /\ ro_cells psegs m (a + AddrAUo.o_gz_header__time) [C8 (Z_to_bv 64 (gzh_time g))]
      /\ ro_cells psegs m (a + AddrAUo.o_gz_header__os) [C4 (Z_to_bv 64 (gzh_os g))]
      /\ ro_cells psegs m (a + AddrAUo.o_gz_header__extra) [C8 (Z_to_bv 64 ex)]
      /\ ro_cells psegs m (a + AddrAUo.o_gz_header__extra_len) [C4 (Z_to_bv 64 (gzh_extra_len g))]
      /\ ro_cells psegs m (a + AddrAUo.o_gz_header__name) [C8 (Z_to_bv 64 nm)]
      /\ ro_cells psegs m (a + AddrAUo.o_gz_header__comment) [C8 (Z_to_bv 64 cm)]
      /\ ro_cells psegs m (a + AddrAUo.o_gz_header__hcrc) [C4 (Z_to_bv 64 (gzh_hcrc g))]
      /\ hdr_bufA m ex (gzh_extra g) /\ hdr_bufA m nm (gzh_name g) /\ hdr_bufA m cm (gzh_comment g)
      /\ obuf_ptrA HA (hkeyA id 1) (gzh_extra g) ex /\ obuf_ptrA HA (hkeyA id 2) (gzh_name g) nm
      /\ obuf_ptrA HA (hkeyA id 3) (gzh_comment g) cm
      /\ 0 <= gzh_time g < 2^64 /\ 0 <= gzh_extra_len g < 2^32
      /\ -2^31 <= gzh_text g < 2^31 /\ -2^31 <= gzh_os g < 2^31 /\ -2^31 <= gzh_hcrc g < 2^31.

(** the record's struct and each of its buffers lie in the tables' footprint *)
Definition TREP_GZ_HDR_FP_A : Prop :=
  forall m t LA HA id a, trepA m t LA HA -> 0 < id -> In id (map fst (DslZlib.zt_heads t)) -> HA id = Some a ->
    let g := DslZlib.hd_lookup (DslZlib.zt_heads t) id in
    (forall x, a <= x < a + Z.of_N SIZEOF_gz_header -> tfpA t LA HA x)
    /\ (forall l p, gzh_extra g = Some l -> HA (hkeyA id 1) = Some p -> forall x, p <= x < p + Z.of_nat (length l) -> tfpA t LA HA x)
    /\ (forall l p, gzh_name g = Some l -> HA (hkeyA id 2) = Some p -> forall x, p <= x < p + Z.of_nat (length l) -> tfpA t LA HA x)
    /\ (forall l p, gzh_comment g = Some l -> HA (hkeyA id 3) = Some p ->
          forall x, p <= x < p + Z.of_nat (length l) -> tfpA t LA HA x).

Lemma hdr_bufA_of : forall m LA HA key o p, obuf_ptrA HA key o p -> obuf_cellsA m LA HA key o -> hdr_bufA m p o.
Proof.
  intros m LA HA key [l|] p HP HC; cbn in HP, HC |- *.
  - destruct HC as (p' & Hp' & IA & RW & P0 & PT & PL & BR). rewrite HP in Hp'. injection Hp' as <-.
    split; [exact P0 |]. split; [exact PT |]. split; [exact (proj1 RW) | exact BR].
  - exact HP.
Qed.

Theorem trepA_gz_hdr : TREP_GZ_HDR_A.
Proof.
  intros m t LA HA id a (IH & WR & HR & ND & VP & RA & IB & VR & NDV) Pid Hin Ha. cbv zeta.
  destruct (hd_splitA (DslZlib.zt_heads t) id gz_header_zero Hin) as (pre & g & post & EH & _ & EL & _).
  rewrite EL.
  assert (HE : head_repA m LA HA (id, g))
    by (apply (proj1 (Forall_forall _ _) HR); rewrite EH; apply in_or_app; right; left; reflexivity).
  destruct HE as (_ & (s & Hs & IA & GC) & OE & ON & OC). rewrite Ha in Hs. injection Hs as <-.
  destruct GC as (A0 & A8 & AB & ex & nm & cm & PE & PN & PC & R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11
                  & R12 & R13 & BND).
  split; [exact A0 |]. split; [exact A8 |]. split; [exact AB |].
  exists ex, nm, cm.
  split; [exact (proj1 R1) |]. split; [exact (proj1 R2) |]. split; [exact (proj1 R4) |].
  split; [exact (proj1 R5) |]. split; [exact (proj1 R6) |]. split; [exact (proj1 R8) |].
  split; [exact (proj1 R10) |]. split; [exact (proj1 R12) |].
  split; [exact (hdr_bufA_of m LA HA _ _ ex PE OE) |].
  split; [exact (hdr_bufA_of m LA HA _ _ nm PN ON) |].
  split; [exact (hdr_bufA_of m LA HA _ _ cm PC OC) |].
  split; [exact PE |]. split; [exact PN |]. split; [exact PC |].
  repeat split; lia.
Qed.

Lemma head_rangeA_tfp : forall t LA HA e r x, In e (DslZlib.zt_heads t) -> In r (head_rangesA HA e) ->
  fst r <= x < fst r + snd r -> tfpA t LA HA x.
Proof.
  intros t LA HA e r x He Hr Hx. right. exists r. split; [| exact Hx].
  unfold trep_rangesA. apply in_or_app; right. apply in_or_app; right. apply in_flat_map. exists e. split; assumption.
Qed.

Theorem trepA_gz_hdr_fp : TREP_GZ_HDR_FP_A.
Proof.
  intros m t LA HA id a TR Pid Hin Ha. cbv zeta.
  destruct (hd_splitA (DslZlib.zt_heads t) id gz_header_zero Hin) as (pre & g & post & EH & _ & EL & _).
  rewrite EL.
  assert (HI : In (id, g) (DslZlib.zt_heads t)) by (rewrite EH; apply in_or_app; right; left; reflexivity).
  split; [| split; [| split]].
  - intros x Hx. apply (head_rangeA_tfp t LA HA (id, g) (a, Z.of_N SIZEOF_gz_header) x HI); [| exact Hx].
    cbn [head_rangesA]. rewrite Ha. apply in_or_app; left. left. reflexivity.
  - intros l p E P x Hx. apply (head_rangeA_tfp t LA HA (id, g) (p, Z.of_nat (length l)) x HI); [| exact Hx].
    cbn [head_rangesA]. apply in_or_app; right. apply in_or_app; left. unfold obuf_rangeA. rewrite E, P. left. reflexivity.
  - intros l p E P x Hx. apply (head_rangeA_tfp t LA HA (id, g) (p, Z.of_nat (length l)) x HI); [| exact Hx].
    cbn [head_rangesA]. apply in_or_app; right. apply in_or_app; right. apply in_or_app; left.
    unfold obuf_rangeA. rewrite E, P. left. reflexivity.
  - intros l p E P x Hx. apply (head_rangeA_tfp t LA HA (id, g) (p, Z.of_nat (length l)) x HI); [| exact Hx].
    cbn [head_rangesA]. apply in_or_app; right. apply in_or_app; right. apply in_or_app; right.
    unfold obuf_rangeA. rewrite E, P. left. reflexivity.
Qed.

(** the record's footprint and the bound on each object's end (U's E7.0f r12b), and the footprint inside the tables' *)
Definition gzrec_fpA (t : DslZlib.zt) (HA : Z -> option Z) (id a : Z) : Prop :=
  0 < id /\ exists s, HA id = Some s /\
  let g := DslZlib.hd_lookup (DslZlib.zt_heads t) id in
  (s <= a < s + Z.of_N SIZEOF_gz_header
   \/ (exists l p, gzh_extra g = Some l /\ HA (hkeyA id 1) = Some p /\ p <= a < p + Z.of_nat (length l))
   \/ (exists l p, gzh_name g = Some l /\ HA (hkeyA id 2) = Some p /\ p <= a < p + Z.of_nat (length l))
   \/ (exists l p, gzh_comment g = Some l /\ HA (hkeyA id 3) = Some p /\ p <= a < p + Z.of_nat (length l))).
Definition gzrec_belowA (t : DslZlib.zt) (HA : Z -> option Z) (id top : Z) : Prop :=
  let g := DslZlib.hd_lookup (DslZlib.zt_heads t) id in
  (forall s, HA id = Some s -> s + Z.of_N SIZEOF_gz_header <= top)
  /\ (forall l p, gzh_extra g = Some l -> HA (hkeyA id 1) = Some p -> p + Z.of_nat (length l) <= top)
  /\ (forall l p, gzh_name g = Some l -> HA (hkeyA id 2) = Some p -> p + Z.of_nat (length l) <= top)
  /\ (forall l p, gzh_comment g = Some l -> HA (hkeyA id 3) = Some p -> p + Z.of_nat (length l) <= top).

Lemma gzrec_fpA_tfp : forall m t LA HA id a, trepA m t LA HA -> In id (map fst (DslZlib.zt_heads t)) ->
  gzrec_fpA t HA id a -> tfpA t LA HA a.
Proof.
  intros m t LA HA id a TR Hin (Pid & s & Hs & R).
  destruct (trepA_gz_hdr_fp m t LA HA id s TR Pid Hin Hs) as (F0 & F1 & F2 & F3).
  destruct R as [R | [(l & p & E & P & R) | [(l & p & E & P & R) | (l & p & E & P & R)]]].
  - exact (F0 a R).
  - exact (F1 l p E P a R).
  - exact (F2 l p E P a R).
  - exact (F3 l p E P a R).
Qed.
