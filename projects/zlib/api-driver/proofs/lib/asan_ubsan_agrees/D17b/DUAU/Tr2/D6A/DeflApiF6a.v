(*                      (                         ;                    start,        order,            ed.2 MINE): the AU edition of
   the 11-15 Both D17b/Both/D6A/DeflApiF6a.v (      unreplayed copy, 0 replay lines), names kept (   ), by the Both route:
   port_r4 +            , retarget_r5 +             (                         ).
   The route holds because the AU r2 deflate, deflate_stored, deflate_fast and deflate_slow are EQUAL up to addresses
   to the 11-15 Both asan-ubsan build's (14740 / 5228 / 6020 / 7300 bytes, the same instruction counts; their 14
   differing instructions are low halves of PC-relative pairs that name the same symbol + offset on both: the shadow
   .got slot, z_errmsg's .got slot, configuration_table, _length_code, _dist_code, and one .rodata constant whose
   loaded value is equal), and the data they read is equal (_length_code / _dist_code byte-equal;
   configuration_table / z_errmsg: every pointer word names the same symbol + offset).
   Retarget: no image literal (retarget_r5 made no change). Statements and proofs as the 11-15 text. *)
(*            (shared C5               , rules                ):                               ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* unit-d            (ASan deflate() G6;          's        fit,        's        answer): the whole-call contract of
   deflate() on the dsl ASan image, in the footprint form. It is D6U/DeflEarly6u.deflate_run6uge (Defl6xApi.deflate_run6ug
   with the two error messages), carried to ASan the way        's lz_contract6aF r2 (D6A/DeflBlkApiF6a 72f819d4)
   carries lz_contract6u:
   - DeflKitA6a's DKHA at FR = 0 and DeflKitF6a's DKF, the run as mstepsF over the caller's RNG, AF6a in the post;
   - the heap and the fake frame exactly as lz_contract6aF r2 (deflate() reaches build_tree's __asan_stack_malloc_1
     through the block functions), with the stack's writable shadow;
   - the trees tables' shadow, and DeflPremA.dcfg_okA (RELRO unwritten, the configuration table's shadow);
   - U's pointer facts ([DPTRSA] = Defl6uApi.DPTRS6u) and the input disjunction;
   - the two messages the front stores ([ZMSG_SE_A] / [ZMSG_BE_A]: z_errmsg[4] and [7], read through the .got cell
     [GOT_ZERRMSG_A]; [zmsg_cellsA] by vm_compute over the ROM, for G0);
   - when gzhead <> 0, the record in cell form: [gzx_cellsA] (D6U/Defl6x_1.gzx_cells on s6a_segs), [gzx_apartA]
     (Defl6xApi.gzx_apart6u over deflate()'s ASan write regions, the fake frame included) and DeflPremA.gzx_shA.
   Statement and one ROM lemma. NEW.
   r1 (unit-d       ;          's        FIT): [gzx_apartA] gains a LAST conjunct, the extra pointer apart from the
   stack window even for an empty field (__asan_memcpy(.., extra, 0) takes src <= sp' - AM_STK \/ sp' <= src at any
   length; the length-L clause before it is empty when L = 0); and (         's        FIT of        's
   lz_contract6aF r3) [deflate_run6agF] takes G4's three call-memory facts the call can give and G4 had no source for:
   the fake frame's place [fakeA] (DflA6a_9.FAKEA word for word), the head table's writable window and the state's
   own. REPLACE on 26ddee91.
   r2 (unit-d, S17): the messages' .got cell and the two strings through AddrA's names (the same numerals at set 16):
   the .got moves at S17. REPLACE on f36ba7e5.
   r3 (unit-d,          's        FIT of        's lz_contract6aF r4 (c)): [deflate_run6agF] takes the stack window's
   shadow in the footprint, next to (a) (the state's writable window): build_tree's real-stack fallback poisons it.
   REPLACE on 297e992c.
   r4 (unit-d, G1,          ;             's        W4 fit): [deflate_run6agF]'s post gains a LAST conjunct,
   FrameA.fk_keep_out over ZRFo: agree_out over ZRFo ++ fake_out lets the run write anywhere in the fake region, and
   deflate_hkA's post must keep the caller's live fake frames. Every stage already gives it (DeflStgA r2 (f)); the
   chain threads it (DeflChainA r3). REPLACE on 7f946596.
   r5 (unit-d, F4:                  /        FIT,          ; the NARROW form): [fakeA] takes LB; the z_stream's row
   may lie inside a live fake frame of LB (DeflBlkApiF6a r5's fake_okA), every other region stays apart;
   deflate_run6agF passes LB to it and to lz_apart_fake. REPLACE on 6e8b6d44. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel DSLayout ZSLayout FillWinMem RomRead TreesRod.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees TreeModel DeflateLz DeflateBlk Deflate DeflateGz FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflBlkApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require DeflBlkApi6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtFrameFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require STower.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** * The two error messages: z_errmsg[Z_NEED_DICT - Z_STREAM_ERROR] and z_errmsg[Z_NEED_DICT - Z_BUF_ERROR] *)
Definition GOT_ZERRMSG_A : Z := AddrAU.a_deflate_3.
Definition ZMSG_SE_A : Z := AddrAU.d_zutil____str__4.
Definition ZMSG_BE_A : Z := AddrAU.d_zutil____str__7.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

(* the .got cell and the two table entries the front reads (RELRO, so the ROM's bytes) *)
Lemma zmsg_cellsA : forall m, DeflPremA.relro_noneA m ->
  cell s6a_segs m GOT_ZERRMSG_A 8 AddrAU.d_z_errmsg
  /\ cell s6a_segs m (AddrAU.d_z_errmsg + 32) 8 ZMSG_SE_A /\ cell s6a_segs m (AddrAU.d_z_errmsg + 56) 8 ZMSG_BE_A.
Proof.
  intros m HR. unfold cell, GOT_ZERRMSG_A.
  split; [|split];
    rewrite (DeflPremA.relro_rdnA m) by (exact HR || (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_LO,
                                           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_HI; lia));
    (etransitivity; [vm_compute; reflexivity|]); f_equal;
    apply STower.bytes_eq_of_unsigned'; vm_compute; reflexivity.
Qed.

(** * U's pointer facts for deflate() (D6U/Defl6uApi.DPTRS6u) *)
Record DPTRSA (S : Z) (p : ds_ptrs) (zp : zs_ptrs) : Prop := {
  dpa_S : 0 < S;
  dpa_strm : 0 < p_strm p;
  dpa_in : 0 <= zp_in zp;
  dpa_za : 0 < zp_zalloc zp < 2 ^ 64;
  dpa_zf : 0 < zp_zfree zp < 2 ^ 64 }.

(** * The gzip header record (D6U/Defl6x_1's gzx_buf / gzx_str / gzx_cells, on the ASan image) *)
Definition gzx_bufA (o : option (list Z)) (E n : Z) (m : word -> option byte) : Prop :=
  match o with
  | None => E = 0
  | Some l => 0 < E /\ E + n < 2 ^ 64 /\ cells s6a_segs m E 1 1 n (buf_get l)
              /\ (forall i, 0 <= i < n -> 0 <= buf_get l i < 256)
  end.

Definition gzx_strA (o : option (list Z)) (P : Z) (m : word -> option byte) : Prop :=
  match o with
  | None => P = 0
  | Some l => 0 < P /\ P + Z.of_nat (DeflPremA.nul_lenA l) + 1 < 2 ^ 64
              /\ cells s6a_segs m P 1 1 (Z.of_nat (DeflPremA.nul_lenA l) + 1) (buf_get l)
              /\ (forall i, 0 <= i <= Z.of_nat (DeflPremA.nul_lenA l) -> 0 <= buf_get l i < 256)
  end.

(* the struct at G (riscv64 LP64: text 0, time 8, os 20, extra 24, extra_len 32, name 40, comment 56, hcrc 68) *)
Definition gzx_cellsA (m : word -> option byte) (G E N C : Z) (h : gz_header) : Prop :=
  0 < G /\ G + 80 <= 2 ^ 64 /\ G mod 8 = 0
  /\ cell s6a_segs m G 4 (gzh_text h mod 2 ^ 32) /\ -2 ^ 31 <= gzh_text h < 2 ^ 31
  /\ cell s6a_segs m (G + 8) 8 (gzh_time h) /\ 0 <= gzh_time h < 2 ^ 64
  /\ cell s6a_segs m (G + 20) 4 (gzh_os h mod 2 ^ 32)
  /\ cell s6a_segs m (G + 24) 8 E /\ 0 <= E < 2 ^ 64
  /\ cell s6a_segs m (G + 32) 4 (gzh_extra_len h) /\ 0 <= gzh_extra_len h < 2 ^ 32
  /\ cell s6a_segs m (G + 40) 8 N /\ 0 <= N < 2 ^ 64
  /\ cell s6a_segs m (G + 56) 8 C /\ 0 <= C < 2 ^ 64
  /\ cell s6a_segs m (G + 68) 4 (gzh_hcrc h mod 2 ^ 32) /\ -2 ^ 31 <= gzh_hcrc h < 2 ^ 31
  /\ gzx_bufA (gzh_extra h) E (Z.land (gzh_extra_len h) 65535) m
  /\ gzx_strA (gzh_name h) N m /\ gzx_strA (gzh_comment h) C m.

(* the 8 struct cells the header stages read, (offset, width) (D6U/Defl6x_1.gzx_rcells) *)
Definition gzx_rcellsA : list (Z * Z) := [(0, 4); (8, 8); (20, 4); (24, 8); (32, 4); (40, 8); (56, 8); (68, 4)].

(* every region deflate() may write: the whole stack window below sp, the state, its four arrays, the strm, the whole
   output buffer, and the fake frame *)
Definition gzx_regionsA (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (sp K : Z) (L : ABase.alayout)
    : franges :=
  [(sp - K, K); (S, ds6a_SIZE); (p_window p, 2 * ds_w_size ds); (p_prev p, 2 * ds_w_size ds);
   (p_head p, 2 * ds_hash_size ds); (p_pending_buf p, ds_lit_bufsize ds * 4); (p_strm p, zsl_SIZE);
   (zp_out zp, Z.of_nat (length (cs_out_rev (ds_strm ds))) + cs_avail_out (ds_strm ds))] ++ FrameA.fake_out L.

Definition gzx_apartA (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (sp K : Z) (L : ABase.alayout)
    (G E N C : Z) (h : gz_header) : Prop :=
  (forall o w, In (o, w) gzx_rcellsA -> disj_franges (gzx_regionsA S p zp ds sp K L) (G + o) w)
  /\ (E <> 0 -> disj_franges (gzx_regionsA S p zp ds sp K L) E (Z.land (gzh_extra_len h) 65535))
  /\ (forall l, gzh_name h = Some l ->
        disj_franges (gzx_regionsA S p zp ds sp K L) N (Z.of_nat (DeflPremA.nul_lenA l) + 1))
  /\ (forall l, gzh_comment h = Some l ->
        disj_franges (gzx_regionsA S p zp ds sp K L) C (Z.of_nat (DeflPremA.nul_lenA l) + 1))
  /\ (E <> 0 -> E + 1 <= sp - K \/ sp <= E).

(** * r1: the fake frame apart from the kit, in LowMem / HighMem, 8-aligned, above the image (       's
    DflA6a_9.FAKEA, restated so this file does not import the stage proofs) *)
Definition fakeA (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (sp K : Z) (L : ABase.alayout)
    (LB : list ABase.ablock) : Prop :=
  amem_rng (ABase.al_fake L) AFake_iface.FAKESZ /\ ABase.al_fake L mod 8 = 0 /\ IMG6A_HI <= ABase.al_fake L
  /\ Forall (fun r => fst r + snd r <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= fst r) (zr_regions_ns K S sp p zp ds)
  /\ fake_okA L LB (p_strm p, zsl_SIZE).

(** * deflate(), entry to return, over DeflateGz.deflate_core_g with the record gzh *)
Definition deflate_run6agF
    (AHEAPa : ABase.alayout -> footprint -> AsanCtrl.astate -> list ABase.ablock -> (word -> option byte) -> Prop)
    (ROM : (word -> option byte) -> Prop) (K : Z)
    (SAFEG : gz_header -> deflate_state -> Z -> Prop) : Prop :=
  forall (RNG : footprint) (L : ABase.alayout) (st : AsanCtrl.astate) (LB : list ABase.ablock)
         (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state)
         (flush : Z) (ra : word) (sp : Z) (regs : bvmap 5 word) (gzh : gz_header) (E N C : Z),
    (* the runtime contracts the block functions' callees take (lz_contract6aF r2) *)
    BtFrameFk6a.stack_malloc_run6aPFk AHEAPa 1 -> FrameA.fake_release_a AHEAPa ->
    (* the kit at the call, as lz_contract6aF *)
    DKHA ROM mem S p zp ds flush ra sp K 0 -> DKF RNG K S sp p zp ds ->
    (* U's pointer facts, the input disjunction and the two messages (deflate_run6uge) *)
    DPTRSA S p zp -> 0 < zp_in zp \/ cs_avail_in (ds_strm ds) = 0 ->
    zp_msg zp (MSG_ERR Z_STREAM_ERROR) = ZMSG_SE_A -> zp_msg zp (MSG_ERR Z_BUF_ERROR) = ZMSG_BE_A ->
    (* the tables, RELRO and the configuration table, the stack's writable shadow *)
    TreesApiF6a.trees_tab_shz mem -> DeflPremA.dcfg_okA mem -> ShadowWrA.stk_shw s6a_segs mem sp K ->
    (* the heap (lz_contract6aF r2) *)
    AHEAPa L RNG st LB mem -> AFake_iface.afake_rng L RNG -> getr regs 4 = zw RTlsA.RATP_A ->
    RunConst.ATOP + 4096 + K <= sp -> sp <= ABase.al_top L ->
    lz_apart_fake L LB S p zp ds -> lz_live LB S p zp ds ->
    (* r1: G4's call-memory facts (the fake frame's place, the head table's and the state's writable windows) *)
    fakeA S p zp ds sp K L LB -> DeflKitA6a.rwin mem (p_head p) (2 * ds_hash_size ds) -> DeflKitA6a.rwin mem S dsl_SIZE ->
    (* r3: the stack window's shadow in the footprint (lz_contract6aF r4 (c)) *)
    rng RNG (ShadowA.shadow_of (sp - K)) (Z.of_nat (ShadowA.nshz (sp - K) K)) ->
    (* the record *)
    (ds_gzhead ds <> 0 -> gzx_cellsA mem (ds_gzhead ds) E N C gzh
                          /\ gzx_apartA S p zp ds sp K L (ds_gzhead ds) E N C gzh
                          /\ DeflPremA.gzx_shA mem RNG (ds_gzhead ds) E N C gzh) ->
    SAFEG gzh ds flush ->
    getr regs 10 = zw (p_strm p) -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
    exists R m',
      mstepsF s6a_segs RNG (mkst regs (zw AddrAU.f_deflate) mem s6a_rom) (mkst R ra m' s6a_rom)
      /\ ZR6a m' S p zp (fst (deflate_core_g gzh ds flush)) /\ AF6a S p zp ds sp K 0 m'
      /\ getr R 10 = zw (snd (deflate_core_g gzh ds flush))
      /\ getr R 2 = zw sp
      /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r)
      /\ agree_out (ZRFo K S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm (fst (deflate_core_g gzh ds flush))))))
                    ++ FrameA.fake_out L) mem m'
      /\ rod6a m'
      /\ ROM m'
      /\ (forall x, mem x <> None -> m' x <> None)
      /\ lzk ds (fst (deflate_core_g gzh ds flush))
      /\ AHEAPa L RNG st LB m'
      /\ getr R 1 = ra
      (* r4: the caller's live blocks and live fake frames keep their bytes outside the call's own regions *)
      /\ FrameA.fk_keep_out (ZRFo K S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm (fst (deflate_core_g gzh ds flush)))))))
                            LB mem m'.

End FXG.
