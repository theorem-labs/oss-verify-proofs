(*                           the one r2 copy of ZtGzHdrU (                     /       ;       trep-law modules live at
   Tr2/Sp), module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.ZtGzHdrU. Body = r2a's D17b/DU/ZtGzHdrU.v (md5         ); its imports
   are already r2's (DU Tr2 LibRepP, DU        ZtRepU / ZtLawsPfU, DUImg / AddrU), no short DP / DU twin names (   ).
   ONE edit kind, the     qualified-name rule: 1 x D17b.DU.ZtRepU.x -> D17b.DU.Tr2.Sp.ZtRepU.x.
   Names and meaning unchanged; importers re-point D17b.DU ZtGzHdrU -> D17b.DU.Tr2.Sp ZtGzHdrU. By                     *)
(*              (Part D E15 M1,           ; shape ruled by                    ,                    ): TREP_GZ_HDR, the
   trep law beside ZtRepU.TREP_GZ_r2 for deflate()'s gzip header states (deflate.c 1.3.1, GZIP_STATE .. HCRC_STATE with a
   non-NULL gzhead). Exactly the reads: the struct's text, time, os, extra pointer, extra_len, name pointer, comment
   pointer and hcrc (deflate() writes its own XFL byte and never reads xflags, the *_max fields or done), and the bytes
   of the three buffers, all equal to [hd_lookup (zt_heads t) id]'s fields. The definition is a DRAFT for ZtRepU (beside
   TREP_GZ_r2,              lays it there); the proof follows unit-d's trep_gz_r2_ok (ZtGzU). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader DeflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZtRepU ZtLawsPfU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** a header buffer field as the header states read it: Z_NULL, or a non-NULL pointer to the field's bytes *)
Definition hdr_buf (m : mem) (p : Z) (o : option (list Z)) : Prop :=
  match o with
  | None => p = 0
  | Some l => 0 < p /\ p + Z.of_nat (length l) < 2^64 /\ ro_cells psegs m p [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepU.zbytes l] /\ Forall (fun v => 0 <= v < 256) l
  end.

Definition TREP_GZ_HDR : Prop :=
  forall m t LA HA id a, trep m t LA HA -> 0 < id -> HA id = Some a ->
    let g := DslZlib.hd_lookup (DslZlib.zt_heads t) id in
    0 < a /\ a mod 8 = 0 /\ a + 2^8 <= 2^64
    /\ exists ex nm cm : Z,
      ro_cells psegs m (a + AddrU.o_gz_header__text) [C4 (Z_to_bv 64 (gzh_text g))]
      /\ ro_cells psegs m (a + AddrU.o_gz_header__time) [C8 (Z_to_bv 64 (gzh_time g))]
      /\ ro_cells psegs m (a + AddrU.o_gz_header__os) [C4 (Z_to_bv 64 (gzh_os g))]
      /\ ro_cells psegs m (a + AddrU.o_gz_header__extra) [C8 (Z_to_bv 64 ex)]
      /\ ro_cells psegs m (a + AddrU.o_gz_header__extra_len) [C4 (Z_to_bv 64 (gzh_extra_len g))]
      /\ ro_cells psegs m (a + AddrU.o_gz_header__name) [C8 (Z_to_bv 64 nm)]
      /\ ro_cells psegs m (a + AddrU.o_gz_header__comment) [C8 (Z_to_bv 64 cm)]
      /\ ro_cells psegs m (a + AddrU.o_gz_header__hcrc) [C4 (Z_to_bv 64 (gzh_hcrc g))]
      /\ hdr_buf m ex (gzh_extra g) /\ hdr_buf m nm (gzh_name g) /\ hdr_buf m cm (gzh_comment g)
      (* the pointers are the ones HA files for the three buffers (what TREP_GZ_HDR_FP's footprint is stated over) *)
      /\ obuf_ptr HA (hkey id 1) (gzh_extra g) ex /\ obuf_ptr HA (hkey id 2) (gzh_name g) nm
      /\ obuf_ptr HA (hkey id 3) (gzh_comment g) cm
      (* extra_len: the 4-byte cell's range (head_rep's after HDR-RANGE; W1's gzx_cells takes < 2^32) *)
      /\ 0 <= gzh_time g < 2^64 /\ 0 <= gzh_extra_len g < 2^32
      /\ -2^31 <= gzh_text g < 2^31 /\ -2^31 <= gzh_os g < 2^31 /\ -2^31 <= gzh_hcrc g < 2^31.

(** M1's companion law (                   ,                   ): the record's struct and each of its buffers lie in the
    tables' footprint, so LibRepP's strm_tfp_apart (and tfp below ATOP <= lo) give the header walks' apartness
    (       's gzx_apart6u). Like TREP_GZ_HDR it states only that: head_ranges is inside trep_ranges *)
Definition TREP_GZ_HDR_FP : Prop :=
  forall m t LA HA id a, trep m t LA HA -> 0 < id -> HA id = Some a ->
    let g := DslZlib.hd_lookup (DslZlib.zt_heads t) id in
    (forall x, a <= x < a + Z.of_N SIZEOF_gz_header -> tfp t LA HA x)
    /\ (forall l p, gzh_extra g = Some l -> HA (hkey id 1) = Some p -> forall x, p <= x < p + Z.of_nat (length l) -> tfp t LA HA x)
    /\ (forall l p, gzh_name g = Some l -> HA (hkey id 2) = Some p -> forall x, p <= x < p + Z.of_nat (length l) -> tfp t LA HA x)
    /\ (forall l p, gzh_comment g = Some l -> HA (hkey id 3) = Some p ->
          forall x, p <= x < p + Z.of_nat (length l) -> tfp t LA HA x).

(** one buffer field of a header's trep *)
Lemma hdr_buf_of : forall m LA HA key o p, obuf_ptr HA key o p -> obuf_cells m LA HA key o -> hdr_buf m p o.
Proof.
  intros m LA HA key [l|] p HP HC; cbn in HP, HC |- *.
  - destruct HC as (p' & Hp' & IA & RW & P0 & PT & PL & BR). rewrite HP in Hp'. injection Hp' as <-.
    split; [exact P0 |]. split; [exact PT |]. split; [exact (proj1 RW) | exact BR].
  - exact HP.
Qed.

Theorem trep_gz_hdr_ok : TREP_GZ_HDR.
Proof.
  intros m t LA HA id a (IH & WR & HR & ND & HK & RA & IB & VR & NDV) Pid Ha. cbv zeta.
  destruct (hd_split (DslZlib.zt_heads t) id gz_header_zero (HK id a Pid Ha)) as (pre & g & post & EH & _ & EL & _).
  rewrite EL.
  assert (HE : head_rep m LA HA (id, g))
    by (apply (proj1 (Forall_forall _ _) HR); rewrite EH; apply in_or_app; right; left; reflexivity).
  destruct HE as (_ & (s & Hs & IA & GC) & OE & ON & OC). rewrite Ha in Hs. injection Hs as <-.
  destruct GC as (A0 & A8 & AB & ex & nm & cm & PE & PN & PC & R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11
                  & R12 & R13 & BND).
  split; [exact A0 |]. split; [exact A8 |]. split; [exact AB |].
  exists ex, nm, cm.
  split; [exact (proj1 R1) |]. split; [exact (proj1 R2) |]. split; [exact (proj1 R4) |].
  split; [exact (proj1 R5) |]. split; [exact (proj1 R6) |]. split; [exact (proj1 R8) |].
  split; [exact (proj1 R10) |]. split; [exact (proj1 R12) |].
  split; [exact (hdr_buf_of m LA HA _ _ ex PE OE) |].
  split; [exact (hdr_buf_of m LA HA _ _ nm PN ON) |].
  split; [exact (hdr_buf_of m LA HA _ _ cm PC OC) |].
  split; [exact PE |]. split; [exact PN |]. split; [exact PC |].
  repeat split; lia.
Qed.

(** a range of a known header's head_ranges is in the footprint *)
Lemma head_range_tfp : forall t LA HA e r x, In e (DslZlib.zt_heads t) -> In r (head_ranges HA e) ->
  fst r <= x < fst r + snd r -> tfp t LA HA x.
Proof.
  intros t LA HA e r x He Hr Hx. right. exists r. split; [| exact Hx].
  unfold trep_ranges. apply in_or_app; right. apply in_or_app; right. apply in_flat_map. exists e. split; assumption.
Qed.

Theorem trep_gz_hdr_fp_ok : TREP_GZ_HDR_FP.
Proof.
  intros m t LA HA id a (IH & WR & HR & ND & HK & RA & IB & VR & NDV) Pid Ha. cbv zeta.
  destruct (hd_split (DslZlib.zt_heads t) id gz_header_zero (HK id a Pid Ha)) as (pre & g & post & EH & _ & EL & _).
  rewrite EL.
  assert (HI : In (id, g) (DslZlib.zt_heads t)) by (rewrite EH; apply in_or_app; right; left; reflexivity).
  split; [| split; [| split]].
  - intros x Hx. apply (head_range_tfp t LA HA (id, g) (a, Z.of_N SIZEOF_gz_header) x HI); [| exact Hx].
    cbn [head_ranges]. rewrite Ha. apply in_or_app; left. left. reflexivity.
  - intros l p E P x Hx. apply (head_range_tfp t LA HA (id, g) (p, Z.of_nat (length l)) x HI); [| exact Hx].
    cbn [head_ranges]. apply in_or_app; right. apply in_or_app; left. unfold obuf_range. rewrite E, P. left. reflexivity.
  - intros l p E P x Hx. apply (head_range_tfp t LA HA (id, g) (p, Z.of_nat (length l)) x HI); [| exact Hx].
    cbn [head_ranges]. apply in_or_app; right. apply in_or_app; right. apply in_or_app; left.
    unfold obuf_range. rewrite E, P. left. reflexivity.
  - intros l p E P x Hx. apply (head_range_tfp t LA HA (id, g) (p, Z.of_nat (length l)) x HI); [| exact Hx].
    cbn [head_ranges]. apply in_or_app; right. apply in_or_app; right. apply in_or_app; right.
    unfold obuf_range. rewrite E, P. left. reflexivity.
Qed.

(** E7.0f r12b DRAFT (                    , for             's ruling): the record's footprint (the struct and its three
    buffers) and the bound on each object's end, as deflate's statements take them from the arm *)
Definition gzrec_fp (t : DslZlib.zt) (HA : Z -> option Z) (id a : Z) : Prop :=
  0 < id /\ exists s, HA id = Some s /\
  let g := DslZlib.hd_lookup (DslZlib.zt_heads t) id in
  (s <= a < s + Z.of_N SIZEOF_gz_header
   \/ (exists l p, gzh_extra g = Some l /\ HA (hkey id 1) = Some p /\ p <= a < p + Z.of_nat (length l))
   \/ (exists l p, gzh_name g = Some l /\ HA (hkey id 2) = Some p /\ p <= a < p + Z.of_nat (length l))
   \/ (exists l p, gzh_comment g = Some l /\ HA (hkey id 3) = Some p /\ p <= a < p + Z.of_nat (length l))).
Definition gzrec_below (t : DslZlib.zt) (HA : Z -> option Z) (id top : Z) : Prop :=
  let g := DslZlib.hd_lookup (DslZlib.zt_heads t) id in
  (forall s, HA id = Some s -> s + Z.of_N SIZEOF_gz_header <= top)
  /\ (forall l p, gzh_extra g = Some l -> HA (hkey id 1) = Some p -> p + Z.of_nat (length l) <= top)
  /\ (forall l p, gzh_name g = Some l -> HA (hkey id 2) = Some p -> p + Z.of_nat (length l) <= top)
  /\ (forall l p, gzh_comment g = Some l -> HA (hkey id 3) = Some p -> p + Z.of_nat (length l) <= top).

(** the record's footprint is in the tables' footprint (the arm's way to the apartness premise, with strm_tfp_apart) *)
Lemma gzrec_fp_tfp : forall m t LA HA id a, trep m t LA HA -> gzrec_fp t HA id a -> tfp t LA HA a.
Proof.
  intros m t LA HA id a TR (Pid & s & Hs & R).
  destruct (trep_gz_hdr_fp_ok m t LA HA id s TR Pid Hs) as (F0 & F1 & F2 & F3).
  destruct R as [R | [(l & p & E & P & R) | [(l & p & E & P & R) | (l & p & E & P & R)]]].
  - exact (F0 a R).
  - exact (F1 l p E P a R).
  - exact (F2 l p E P a R).
  - exact (F3 l p E P a R).
Qed.
