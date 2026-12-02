(*              (Part D, ZD_P,           ): the P twin of unit-d's          (                  ): the law
   ZdBoundP.deflateBound_stmtP0_holds takes (TREP_GZ_r2's shape over ZdRawP.gz_hdr_cells, stated inline because
   ZtRepP has no TREP_GZ_r2) for ZtRepP's trep: the struct's five cells and the two C strings deflateBound reads, from
   head_rep at the id. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader DeflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRawU.   (* gz_strl: image free, as ZdBoundP uses it *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRawP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import ZtRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import ZtLawsPfP. (*      (             , for K00 under    ): was D17b.DP *)
Import ListNotations.
Open Scope Z_scope.

(** *** C strings in a model buffer *)
Lemma zstrlen_le : forall l, (zstrlen l <= length l)%nat.
Proof. induction l as [|c l IH]; cbn; [lia|]. destruct (c =? 0); lia. Qed.
Lemma zstrlen_lt : forall l, In 0 l -> (zstrlen l < length l)%nat.
Proof.
  induction l as [|c l IH]; intros H; [destruct H|]. cbn. destruct (Z.eqb_spec c 0); [lia|].
  destruct H as [E|H]; [congruence|]. specialize (IH H). lia.
Qed.
Lemma zstrlen_split : forall l, In 0 l -> l = firstn (zstrlen l) l ++ 0 :: skipn (S (zstrlen l)) l.
Proof.
  induction l as [|c l IH]; intros H; [destruct H|]. cbn. destruct (Z.eqb_spec c 0) as [->|NE]; [reflexivity|].
  destruct H as [E|H]; [congruence|]. cbn. f_equal. exact (IH H).
Qed.
Lemma zstrlen_nz : forall l, Forall (fun v => v <> 0) (firstn (zstrlen l) l).
Proof.
  induction l as [|c l IH]; cbn; [constructor|]. destruct (Z.eqb_spec c 0) as [->|NE]; cbn; [constructor|].
  constructor; [exact NE| exact IH].
Qed.

(** the bytes a C-string reader sees before the NUL *)
Definition strbytes (o : option (list Z)) : list byte :=
  match o with Some l => map (fun v => Z_to_bv 8 v) (firstn (zstrlen l) l) | None => [] end.

Lemma byte_nz : forall v, 0 < v < 256 -> bv_unsigned (Z_to_bv 8 v) <> 0.
Proof.
  intros v Hv E. rewrite Z_to_bv_unsigned in E. unfold bv_wrap, bv_modulus in E.
  change (2 ^ Z.of_N 8) with 256 in E. rewrite Z.mod_small in E by lia. lia.
Qed.

(** one string field (name or comment) of a header *)
Lemma str_field : forall m LA HA key o p, obuf_ptr HA key o p -> obuf_cells m LA HA key o ->
  (forall l, o = Some l -> In 0 l) ->
  0 <= p < 2^64 /\ ZdRawP.gz_str_ok m p (strbytes o) /\ gz_strlen1 o = ZdRawU.gz_strl p (strbytes o)
  /\ Z.of_nat (length (strbytes o)) < 2^16.
Proof.
  intros m LA HA key [l|] p HP HC NUL.
  - cbn in HP. destruct HC as (p' & Hp' & IA & RW & P0 & PT & PL & BR). rewrite HP in Hp'. injection Hp' as <-.
    specialize (NUL l eq_refl).
    pose proof (zstrlen_lt l NUL) as LT. cbn [strbytes]. rewrite length_map, length_firstn.
    replace (Nat.min (zstrlen l) (length l)) with (zstrlen l) by lia.
    split; [lia|]. split; [| split; [unfold gz_strlen1, ZdRawU.gz_strl; rewrite (proj2 (Z.eqb_neq p 0)) by lia;
                                     rewrite length_map, length_firstn; lia| lia]].
    intros _. split; [| split].
    + destruct RW as [[_ BY] _]. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtRepP.zbytes in BY. cbn [cells_bytes cbytes] in BY. rewrite app_nil_r in BY.
      rewrite (zstrlen_split l NUL) in BY. rewrite map_app in BY. cbn [map] in BY.
      replace (map (fun v => Z_to_bv 8 v) (firstn (zstrlen l) l) ++ Z_to_bv 8 0 :: map (fun v => Z_to_bv 8 v) (skipn (S (zstrlen l)) l))
        with ((map (fun v => Z_to_bv 8 v) (firstn (zstrlen l) l) ++ [Z_to_bv 8 0]) ++ map (fun v => Z_to_bv 8 v) (skipn (S (zstrlen l)) l))
        in BY by (rewrite <- app_assoc; reflexivity).
      apply (proj1 (bytes_at_app _ _ _ _ _)) in BY. exact (proj1 BY).
    + pose proof (zstrlen_nz l) as NZ. assert (BRf : Forall (fun v => 0 <= v < 256) (firstn (zstrlen l) l)).
      { rewrite <- (firstn_skipn (zstrlen l) l) in BR. apply Forall_app in BR. exact (proj1 BR). }
      apply Forall_map. rewrite Forall_forall in NZ, BRf |- *. intros v Hv. apply byte_nz.
      specialize (NZ v Hv). specialize (BRf v Hv). lia.
    + rewrite length_map, length_firstn. lia.
  - cbn in HP. subst p. cbn. split; [lia|]. split; [intros H; exfalso; exact (H eq_refl)|]. split; [reflexivity| lia].
Qed.

Lemma wrap32_small : forall x, 0 <= x < 2^32 -> wrap32 x = x.
Proof.
  intros x Hx. unfold wrap32. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia.
  apply Z.mod_small. exact Hx.
Qed.

(** *** the law *)
Theorem trep_gz_r2P_ok : forall m t LA HA id a, trep m t LA HA -> 0 < id -> HA id = Some a ->
    (forall l, gzh_name (DslZlib.hd_lookup (DslZlib.zt_heads t) id) = Some l -> In 0 l) ->
    (forall l, gzh_comment (DslZlib.hd_lookup (DslZlib.zt_heads t) id) = Some l -> In 0 l) ->
    exists ex xl nm cm hc nbs cbs, ZdRawP.gz_hdr_cells m a ex xl nm nbs cm cbs hc
      /\ (match gzh_extra (DslZlib.hd_lookup (DslZlib.zt_heads t) id) with
          | Some _ => wrap32 (2 + wrap32 (gzh_extra_len (DslZlib.hd_lookup (DslZlib.zt_heads t) id))) | None => 0 end)
         = (if ex =? 0 then 0 else (xl + 2) mod 2^32)
      /\ gz_strlen1 (gzh_name (DslZlib.hd_lookup (DslZlib.zt_heads t) id)) = ZdRawU.gz_strl nm nbs
      /\ gz_strlen1 (gzh_comment (DslZlib.hd_lookup (DslZlib.zt_heads t) id)) = ZdRawU.gz_strl cm cbs
      /\ (if negb (gzh_hcrc (DslZlib.hd_lookup (DslZlib.zt_heads t) id) =? 0) then 2 else 0) = (if hc =? 0 then 0 else 2).
Proof.
  intros m t LA HA id a (IH & WR & HR & ND & HK & RA & IB & VR & NDV) Pid Ha NULn NULc.
  destruct (hd_split (DslZlib.zt_heads t) id gz_header_zero (HK id a Pid Ha)) as (pre & g & post & EH & _ & EL & _).
  rewrite EL in *.
  assert (HE : head_rep m LA HA (id, g)) by (apply (proj1 (Forall_forall _ _) HR); rewrite EH; apply in_or_app; right; left; reflexivity).
  destruct HE as (_ & (s & Hs & IA & GC) & OE & ON & OC). rewrite Ha in Hs. injection Hs as <-.
  destruct GC as (A0 & A8 & AB & ex & nm & cm & PE & PN & PC & R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & BND).
  destruct (str_field m LA HA _ _ nm PN ON NULn) as (NMB & NMok & NMeq & NML).
  destruct (str_field m LA HA _ _ cm PC OC NULc) as (CMB & CMok & CMeq & CML).
  assert (EXB : 0 <= ex < 2^64 /\ (gzh_extra g <> None -> ex <> 0)).
  { destruct (gzh_extra g) as [l|] eqn:Ex; cbn in PE.
    - cbn in OE. destruct OE as (p' & Hp' & _ & _ & P0 & PT & _). rewrite PE in Hp'. injection Hp' as <-. split; [lia| intros _; lia].
    - subst ex. split; [lia| intros X; exfalso; exact (X eq_refl)]. }
  exists ex, (gzh_extra_len g), nm, cm, (gzh_hcrc g), (strbytes (gzh_name g)), (strbytes (gzh_comment g)).
  split; [| split; [| split; [exact NMeq| split; [exact CMeq| destruct (gzh_hcrc g =? 0); reflexivity]]]].
  - unfold ZdRawP.gz_hdr_cells.
    split; [exact A0|]. split; [exact AB|]. split; [exact A8|].
    split; [exact (proj1 R5)|]. split; [exact (proj1 EXB)|].
    split; [exact (proj1 R6)|]. split; [lia|].
    split; [exact (proj1 R8)|]. split; [exact NMB|]. split; [exact NMok|].
    split; [exact (proj1 R10)|]. split; [exact CMB|]. split; [exact CMok|].
    split; [exact (proj1 R12)|]. split; [lia|]. lia.
  - destruct (gzh_extra g) as [l|] eqn:Ex.
    + rewrite (proj2 (Z.eqb_neq ex 0)) by (apply (proj2 EXB); discriminate).
      rewrite (wrap32_small (gzh_extra_len g)) by lia. unfold wrap32. change 4294967295 with (Z.ones 32).
      rewrite Z.land_ones by lia. f_equal; lia.
    + cbn in PE. subst ex. reflexivity.
Qed.
