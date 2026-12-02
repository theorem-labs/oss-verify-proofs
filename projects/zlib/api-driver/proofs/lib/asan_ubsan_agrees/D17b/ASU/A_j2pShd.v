                                                                                                             
                                    
                                                                                                                                                                                 
                                                                                                           
                                                             
                                                                                                                    
                                                                                                                   
                              
                                                                                                                                                                                                                     
                                                                                                                   
                                                        
                                                                                                                   
                                                                                                                       
                                                                                                                      
                         
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import MainExport. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import MState Mem Cells Step Frame Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.                                       
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pBase A_j2pStk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation asegs := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs.
Local Notation mem := (word -> option byte).

Definition lit_byte (f : mfact) (a : Z) : option Z :=
  match f with
  | MZero (ZLit b) n => if (b <=? a) && (a <? b + n) then Some 0 else None
  | MZeroC (ZLit b) n => if (b <=? a) && (a <? b + n) then Some 0 else None
  | MFill (ZLit b) n c => if (b <=? a) && (a <? b + n) then Some c else None
  | MCell (ZLit b) w (ZLit v) =>
      if (b <=? a) && (a <? b + Z.of_nat w)
      then option_map bv_unsigned (nth_error (cbytes (cellw w v)) (Z.to_nat (a - b))) else None
  | _ => None
  end.

Fixpoint lit_find (fs : list mfact) (a : Z) : option Z :=
  match fs with
  | [] => None
  | f :: fs' => match lit_byte f a with Some z => Some z | None => lit_find fs' a end
  end.

Lemma lit_byte_sound : forall segs V m f a z, mfact_ok segs V m f -> lit_byte f a = Some z ->
  mrd segs m (wa a) = Some (Z_to_bv 8 z) /\ wview segs m (wa a) <> None.
Proof.
  intros segs V m f a z Hf E.
  destruct f as [b w v|b n|b w v|b n|b n c|lo hi|b n|b n|b n]; cbn in E; try discriminate.
  {                                                           
    destruct b as [b| | | | |]; try discriminate. destruct v as [v| | | | |]; try discriminate.
    destruct ((b <=? a) && (a <? b + Z.of_nat w)) eqn:R; [|discriminate].
    apply andb_prop in R as [R1 R2]. apply Z.leb_le in R1. apply Z.ltb_lt in R2.
    destruct (nth_error (cbytes (cellw w v)) (Z.to_nat (a - b))) as [x|] eqn:NX; [|discriminate].
    cbn in E. injection E as <-.
    cbn [mfact_ok zv] in Hf. destruct Hf as [[WF HB] HW].
    pose proof (cells_bytes_length _ WF) as LEN.
    cbn [cells_bytes] in HB, LEN. rewrite app_nil_r in HB, LEN. cbn [cells_size] in HW, LEN.
    assert (KL : (Z.to_nat (a - b) < length (cbytes (cellw w v)))%nat).
    { apply nth_error_Some. rewrite NX. discriminate. }
    destruct HB as (_ & _ & HB). destruct HW as (_ & _ & HW).
    specialize (HB (Z.to_nat (a - b)) KL). specialize (HW (a - b) ltac:(lia)).
    replace (b + Z.of_nat (Z.to_nat (a - b))) with a in HB by lia. replace (b + (a - b)) with a in HW by lia.
    rewrite NX in HB. split; [rewrite HB; f_equal; apply bv_eq; rewrite Z_to_bv_unsigned; symmetry;
                               apply bv_wrap_small; apply bv_unsigned_in_range | exact HW]. }
  all:
    destruct b as [b| | | | |]; try discriminate;
    destruct ((b <=? a) && (a <? b + n)) eqn:R; try discriminate; injection E as <-;
    apply andb_prop in R as [R1 R2]; apply Z.leb_le in R1; apply Z.ltb_lt in R2; cbn [mfact_ok zv] in Hf.
  -             
    destruct Hf as [[_ HB] HW]. cbn [cells_bytes cbytes] in HB. rewrite app_nil_r in HB.
    cbn [cells_size csize] in HW. rewrite Nat.add_0_r in HW. destruct HB as (_ & _ & HB). destruct HW as (_ & _ & HW).
    unfold zeros in HB. rewrite repeat_length in HB.
    specialize (HB (Z.to_nat (a - b)) ltac:(lia)). rewrite nth_error_repeat in HB by lia.
    specialize (HW (a - b) ltac:(lia)).
    replace (b + Z.of_nat (Z.to_nat (a - b))) with a in HB by lia. replace (b + (a - b)) with a in HW by lia.
    split; [exact HB | exact HW].
  -            
    specialize (Hf (a - b) ltac:(lia)). replace (b + (a - b)) with a in Hf by lia.
    split; [unfold mrd; rewrite Hf; reflexivity | unfold wview; rewrite Hf; discriminate].
  -            
    specialize (Hf (a - b) ltac:(lia)). replace (b + (a - b)) with a in Hf by lia.
    split; [unfold mrd; rewrite Hf; reflexivity | unfold wview; rewrite Hf; discriminate].
Qed.

Lemma lit_find_sound : forall segs V m fs a z, Forall (mfact_ok segs V m) fs -> lit_find fs a = Some z ->
  mrd segs m (wa a) = Some (Z_to_bv 8 z) /\ wview segs m (wa a) <> None.
Proof.
  intros segs V m fs a z HF. induction HF as [|f fs Hf HF IH]; intros H; [discriminate|].
  cbn [lit_find] in H. destruct (lit_byte f a) as [z'|] eqn:E; [|exact (IH H)].
  injection H as <-. exact (lit_byte_sound segs V m f a z' Hf E).
Qed.

                                                          
Definition lit_bytes_ok (fs : list mfact) (A : Z) (bs : list byte) : bool :=
  forallb (fun i => match lit_find fs (A + Z.of_nat i) with
                    | Some z => Z.eqb (bv_unsigned (Z_to_bv 8 z)) (bv_unsigned (nth i bs (Z_to_bv 8 0)))
                    | None => false end)
          (seq 0 (length bs)).

Lemma lit_bytes_cells : forall segs V m fs A bs, Forall (mfact_ok segs V m) fs -> lit_bytes_ok fs A bs = true ->
  0 <= A -> A + Z.of_nat (length bs) <= 2 ^ 64 ->
  rw_cells segs m A [CB (length bs) bs].
Proof.
  intros segs V m fs A bs HF HB H0 H1.
  assert (K : forall i, (i < length bs)%nat ->
                mrd segs m (wa (A + Z.of_nat i)) = nth_error bs i /\ wview segs m (wa (A + Z.of_nat i)) <> None).
  { intros i Hi. unfold lit_bytes_ok in HB. rewrite forallb_forall in HB.
    specialize (HB i ltac:(apply in_seq; lia)).
    destruct (lit_find fs (A + Z.of_nat i)) as [z|] eqn:E; [|discriminate].
    apply Z.eqb_eq in HB. apply bv_eq in HB.
    destruct (lit_find_sound segs V m fs _ z HF E) as [K1 K2]. rewrite K1, HB.
    rewrite (nth_error_nth' bs (Z_to_bv 8 0) Hi). split; [reflexivity | exact K2]. }
  split; [split|].
  - cbn. split; [reflexivity| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. split; [lia|]. split; [lia|].
    intros i Hi. exact (proj1 (K i Hi)).
  - cbn [cells_size csize]. rewrite Nat.add_0_r. split; [lia|]. split; [lia|].
    intros i Hi. replace i with (Z.of_nat (Z.to_nat i)) by lia. exact (proj2 (K (Z.to_nat i) ltac:(lia))).
Qed.

Section JB.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : mem) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.

  Lemma j_lit_cells : forall A bs, lit_bytes_ok asan_mem_facts A bs = true ->
    0 <= A -> A + Z.of_nat (length bs) <= 2 ^ 64 -> rw_cells asegs m A [CB (length bs) bs].
  Proof using J. intros A bs H. exact (lit_bytes_cells asegs V m _ A bs (j_mfc en inp w V m mo J) H). Qed.

                                                              
  Lemma j_relro_sh : rw_cells asegs m (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.seg2_lo / 8)) [CB 1024 ABase.ARELRO_SH_BYTES].
  Proof using J.
    change 1024%nat with (length ABase.ARELRO_SH_BYTES).
    apply j_lit_cells; [vm_compute; reflexivity | lia | vm_compute; intro; discriminate].
  Qed.
End JB.
