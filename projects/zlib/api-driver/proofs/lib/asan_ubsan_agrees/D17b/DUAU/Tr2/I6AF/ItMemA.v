(*            (shared C5               , rules                ):                            ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* I6AF (       ,           ,          ): the footprint-form copy of        's              (       ,         ). *)
(*         (ASan (B),           ): the memory of ASan inflate_table's body (after the prologue's memset, before the
   epilogue), for any frame F (fake or real) and aligned sp s1: the body context [itb] (ranges, separations, the
   amem_rng facts and the shadow / mapped facts at the body's entry memory M0), the invariant [ITMEM] (the body writes
   only inside [ITW]: *table, *bits, work, the table, count, offs and s1's slots; the arrays' current contents), and
   the facts every block reads off it: lens, the zero shadow of S / count / offs (shadow_rng_apart: the writes miss
   every shadow byte), mapped bytes. Plus the store lemmas the blocks' posts use. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** the ranges the body writes *)
Definition ITW (S pb F s1 : Z) : franges :=
  [(S + 160, 8); (pb, 4); (S + 808, 576); (S + 1384, 5776); (F + 32, 32); (F + 96, 32); (s1 + 8, 112)].

(** the body's context: ranges, separations, amem_rng, and the shadow / mapped facts at the body's entry memory.
    zlib 1.4 (                 ): the caller's layout is the 1.4 one: lenbits / distbits at S + 136 / S + 140, next
    at S + 160, lens at S + 168, work at S + 808, codes at S + 1384 (AddrAU.o_inflate_state__*; 1.3.1: 120 / 124 / 144 /
    152 / 792 / 1368), and the state is 7176 bytes (ib_dSF / ib_dSs / ib_shS / ib_mapS said 7160) *)
Record itb (M0 : word -> option byte) (S lo codes pb F s1 : Z) (lens : arr) : Prop := ITB {
  ib_S : 0 < S /\ S + 7176 <= 2 ^ 60 /\ S mod 16 = 0;
  ib_F : 0 < F /\ F + 160 <= 2 ^ 60 /\ F mod 32 = 0;
  ib_s1 : 0 < s1 /\ s1 + 256 <= 2 ^ 60 /\ s1 mod 32 = 0;
  ib_pb : pb = S + 136 \/ pb = S + 140;
  ib_lo : 0 <= lo /\ lo + codes <= 320 /\ 0 <= codes <= 288;
  ib_dSF : F + 160 <= S \/ S + 7176 <= F;
  ib_dSs : s1 + 256 <= S \/ S + 7176 <= s1;
  ib_dFs : F + 160 <= s1 \/ s1 + 256 <= F;
  ib_amS : amem_rng S 7176; ib_amF : amem_rng F 160; ib_ams : amem_rng s1 256;
  ib_shS : shz0 s6a_segs M0 S 7176;
  ib_shC : shz0 s6a_segs M0 (F + 32) 32;
  ib_shO : shz0 s6a_segs M0 (F + 96) 32;
  ib_mapS : mapped M0 S 7176; ib_mapF : mapped M0 F 160; ib_maps : mapped M0 s1 256;
  ib_lens : cells s6a_segs M0 (S + 168) 2 2 320 (arr_get lens);
  ib_blens : forall i, 0 <= i < 320 -> 0 <= arr_get lens i < 65536;
  ib_l15 : forall k, 0 <= k < codes -> arr_get lens (lo + k) <= 15
}.

(** the invariant: writes confined to ITW, grows, and the arrays / cells the body keeps. CB bounds count's cells:
    32768 up to the sort (the count phase reads them with lh), 65536 in the main loop (count[len] - 1 as a u16) *)
Definition ITMEM (M0 : word -> option byte) (S pb F s1 CB : Z) (m : word -> option byte) (cnt wk tb : arr)
           (nxt bt : Z) (SV : list (Z * nat * Z)) : Prop :=
  agree_out (ITW S pb F s1) M0 m /\ (forall x, M0 x <> None -> m x <> None)
  /\ cells s6a_segs m (S + 808) 2 2 288 (arr_get wk) /\ arr_len wk = 288
  /\ (forall i, 0 <= i < 288 -> 0 <= arr_get wk i < 65536)
  /\ cells s6a_segs m (S + 1384) 4 4 1444 (arr_get tb) /\ arr_len tb = 1444
  /\ (forall i, 0 <= i < 1444 -> 0 <= arr_get tb i < 2 ^ 32)
  /\ cells s6a_segs m (F + 32) 2 2 16 (arr_get cnt) /\ arr_len cnt = 16
  /\ (forall i, 0 <= i < 16 -> 0 <= arr_get cnt i < CB)
  /\ cell s6a_segs m (S + 160) 8 nxt /\ cell s6a_segs m pb 4 bt
  /\ fcells s6a_segs s1 m SV.

(** offs[1 .. 15] (offs[0] is never written nor read): from the offs block on *)
Definition OFSM (F : Z) (m : word -> option byte) (ofs : arr) : Prop :=
  (forall i, 1 <= i < 16 -> cell s6a_segs m (F + 96 + 2 * i) 2 (arr_get ofs i))
  /\ (forall i, 1 <= i < 16 -> 0 <= arr_get ofs i < 65536).

(** a write that misses offs[1 .. 15] keeps OFSM *)
Lemma OFSM_keep : forall F m ofs (b : Z) bs, OFSM F m ofs -> 0 < F -> F + 160 <= 2 ^ 60 ->
  0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 -> (b + Z.of_nat (length bs) <= F + 98 \/ F + 128 <= b) ->
  OFSM F (wbytes m (zw b) bs) ofs.
Proof.
  intros F m ofs b bs (Hc & Hb) HF0 HF1 Hb0 Hb1 Hd. split; [|exact Hb].
  intros i Hi. apply cell_write_other; [exact (Hc i Hi) | lia | cbn; lia | lia | lia | lia].
Qed.

Section Facts.
Context {M0 : word -> option byte} {S lo codes pb F s1 : Z} {lens : arr}.
Variable B : itb M0 S lo codes pb F s1 lens.
Context {CB : Z}.
Local Notation IM := (ITMEM M0 S pb F s1 CB).

Let HS := ib_S _ _ _ _ _ _ _ _ B. Let HF := ib_F _ _ _ _ _ _ _ _ B. Let Hs1 := ib_s1 _ _ _ _ _ _ _ _ B.
Let Hpb := ib_pb _ _ _ _ _ _ _ _ B. Let HdSF := ib_dSF _ _ _ _ _ _ _ _ B. Let HdSs := ib_dSs _ _ _ _ _ _ _ _ B.
Let HdFs := ib_dFs _ _ _ _ _ _ _ _ B.

(* a client range inside S, F or s1's frame misses every range of ITW but its own *)
Lemma ITM_agree : forall m cnt wk tb nxt bt SV, IM m cnt wk tb nxt bt SV -> agree_out (ITW S pb F s1) M0 m.
Proof. intros m cnt wk tb nxt bt SV H. exact (proj1 H). Qed.
Lemma ITM_grows : forall m cnt wk tb nxt bt SV, IM m cnt wk tb nxt bt SV -> forall x, M0 x <> None -> m x <> None.
Proof. intros m cnt wk tb nxt bt SV H. exact (proj1 (proj2 H)). Qed.

(** lens: never written *)
Lemma ITM_lens : forall m cnt wk tb nxt bt SV, IM m cnt wk tb nxt bt SV -> cells s6a_segs m (S + 168) 2 2 320 (arr_get lens).
Proof.
  intros m cnt wk tb nxt bt SV H.
  apply (cells_agree_out s6a_segs (ITW S pb F s1) M0 m _ _ _ _ _ (ITM_agree _ _ _ _ _ _ _ H)); [| cbn; lia | lia | lia | exact (ib_lens _ _ _ _ _ _ _ _ B)].
  intros x Hx. unfold ITW. cbn [in_franges]. lia.
Qed.

(** the shadow: the writes are client bytes, so every shadow byte keeps its value (shadow_rng_apart) *)
Lemma ITW_apart : forall P len, amem_rng P len -> 0 < len -> disj_franges (ITW S pb F s1) (shadow_of P) (Z.of_nat (nshz P len)).
Proof.
  intros P len HP Hl y Hy Hin. unfold ITW in Hin. cbn [in_franges] in Hin.
  pose proof (ib_amS _ _ _ _ _ _ _ _ B) as AS7176. pose proof (ib_amF _ _ _ _ _ _ _ _ B) as AF.
  pose proof (ib_ams _ _ _ _ _ _ _ _ B) as As.
  pose proof AS7176 as AS.
  destruct Hin as [H|[H|[H|[H|[H|[H|[H|[]]]]]]]].
  - apply (shadow_rng_apart S 7176 P len AS HP Hl y Hy). cbn [in_franges]. left. lia.
  - apply (shadow_rng_apart S 7176 P len AS HP Hl y Hy). cbn [in_franges]. left. lia.
  - apply (shadow_rng_apart S 7176 P len AS HP Hl y Hy). cbn [in_franges]. left. lia.
  - apply (shadow_rng_apart S 7176 P len AS HP Hl y Hy). cbn [in_franges]. left. lia.
  - apply (shadow_rng_apart F 160 P len AF HP Hl y Hy). cbn [in_franges]. left. lia.
  - apply (shadow_rng_apart F 160 P len AF HP Hl y Hy). cbn [in_franges]. left. lia.
  - apply (shadow_rng_apart s1 256 P len As HP Hl y Hy). cbn [in_franges]. left. lia.
Qed.

Lemma ITM_sh : forall m cnt wk tb nxt bt SV, IM m cnt wk tb nxt bt SV ->
  shz0 s6a_segs m S 7176 /\ shz0 s6a_segs m (F + 32) 32 /\ shz0 s6a_segs m (F + 96) 32.
Proof.
  intros m cnt wk tb nxt bt SV H. pose proof (ITM_agree _ _ _ _ _ _ _ H) as AG.
  pose proof (ib_amS _ _ _ _ _ _ _ _ B) as AS7176. pose proof (ib_amF _ _ _ _ _ _ _ _ B) as AF.
  pose proof AS7176 as AS.
  assert (AC : amem_rng (F + 32) 32) by (unfold amem_rng in *; lia).
  assert (AO : amem_rng (F + 96) 32) by (unfold amem_rng in *; lia).
  split; [|split].
  - exact (shz0_agree s6a_segs _ M0 m S 7176 AG (ITW_apart S 7176 AS ltac:(lia)) (ib_shS _ _ _ _ _ _ _ _ B)).
  - exact (shz0_agree s6a_segs _ M0 m (F + 32) 32 AG (ITW_apart (F + 32) 32 AC ltac:(lia)) (ib_shC _ _ _ _ _ _ _ _ B)).
  - exact (shz0_agree s6a_segs _ M0 m (F + 96) 32 AG (ITW_apart (F + 96) 32 AO ltac:(lia)) (ib_shO _ _ _ _ _ _ _ _ B)).
Qed.

(** mapped bytes stay mapped *)
Lemma ITM_map : forall m cnt wk tb nxt bt SV, IM m cnt wk tb nxt bt SV ->
  mapped m S 7176 /\ mapped m F 160 /\ mapped m s1 256.
Proof.
  intros m cnt wk tb nxt bt SV H. pose proof (ITM_grows _ _ _ _ _ _ _ H) as G.
  split; [|split]; intros x Hx; apply G;
    [apply (ib_mapS _ _ _ _ _ _ _ _ B) | apply (ib_mapF _ _ _ _ _ _ _ _ B) | apply (ib_maps _ _ _ _ _ _ _ _ B)]; exact Hx.
Qed.

(** one u16 store into count: the arrays update, the rest of the invariant stays.
    b1 (both image,           ): the slot hull is s1 + 8 .. s1 + 152 (ASan: .. s1 + 120): the both entry slots are
    &table at 120(s1) and F at 144(s1); the body's own stores stay inside ITW's s1 + 8 .. s1 + 120 *)
Lemma ITM_cnt_store : forall m cnt wk tb nxt bt SV k v,
  IM m cnt wk tb nxt bt SV -> 0 <= k < 16 -> 0 <= v < CB ->
  (forall e, In e SV -> let '(o, w, _) := e in 8 <= o /\ o + Z.of_nat w <= 152) ->
  IM (wbytes m (zw (F + 32 + 2 * k)) (Z_to_le_bytes 2 v)) (arr_set cnt k v) wk tb nxt bt SV.
Proof.
  intros m cnt wk tb nxt bt SV k v H Hk Hv HSV.
  destruct H as (AG & GR & Cw & Lw & Bw & Ct & Lt & Bt & Cc & Lc & Bc & Cn & Cb & Fs).
  assert (Hlen : length (Z_to_le_bytes 2 v) = 2%nat) by apply length_Z_to_le_bytes.
  unfold ITMEM. split.
  { apply agree_out_wbytes; [exact AG | lia | rewrite Hlen; lia |]. rewrite Hlen. unfold ITW.
    apply sub_franges_later, sub_franges_later, sub_franges_later, sub_franges_later.
    apply sub_franges_here; lia. }
  split; [intros x Hx; apply wbytes_grows; apply GR; exact Hx|].
  split; [apply cells_write_other; [exact Cw | ..]; rewrite ?Hlen; lia|]. split; [exact Lw|]. split; [exact Bw|].
  split; [apply cells_write_other; [exact Ct | ..]; rewrite ?Hlen; lia|]. split; [exact Lt|]. split; [exact Bt|].
  split.
  { eapply cells_ext; [exact (cells_write_cell s6a_segs m (F + 32) 2 2 16 (arr_get cnt) k v Cc ltac:(lia) Hk ltac:(lia) ltac:(lia))|].
    intros i Hi. cbv beta. rewrite arr_get_set. destruct (Z.eqb_spec k i) as [<-|Hne]; cbn [andb].
    - replace (arr_inb cnt k) with true by (symmetry; apply arr_inb_spec; lia). rewrite Z.eqb_refl. reflexivity.
    - replace (i =? k) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity. }
  split; [rewrite arr_len_set; exact Lc|].
  split; [intros i Hi; rewrite arr_get_set; destruct (_ && _); [lia | apply Bc; exact Hi]|].
  split; [apply cell_write_other; [exact Cn | ..]; rewrite ?Hlen; lia|].
  split; [apply cell_write_other; [exact Cb | ..]; rewrite ?Hlen; lia|].
  unfold fcells in *. rewrite Forall_forall in Fs |- *. intros [[o w] x] Hin. specialize (Fs _ Hin). specialize (HSV _ Hin).
  cbv beta iota in Fs, HSV |- *. apply cell_write_other; [exact Fs | ..]; rewrite ?Hlen; lia.
Qed.
End Facts.
