(*         (Part D, unit E, E15 W3,           ): the whole-call contract of deflate() with a gzip header record on the
   dsl image (D6U), next to Defl6uApi.deflate_run6u (            's              ;          's yes at       ):
   - r2 (                   ,        's         ): the struct part is per read cell (Defl6x_1.gzx_rcells);
   - [gzx_apart6u]: the record's struct and buffers lie apart from everything deflate() writes, with the whole stack
     area (deflate()'s own frame included: the walks read the record through DI's memory after the prologue);
   - [deflate_run6ug ROM SAFEG]: deflate_run6u over DeflateGz.deflate_core_g gzh, with the record's cells
     (Defl6x_1.gzx_cells) at the call when gzhead <> 0. Its other premises and its post are deflate_run6u's, word for
     word: a change to them must reach both definitions (         's        request). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel DSLayout ZSLayout RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DeflBlkApi6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u DS6u Callee6u TreesRod6u DeflBlkApi6u Defl6uApi.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6x_1.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* every region deflate() may write: the whole stack area below sp, the state, its four arrays, the strm and the
   whole output buffer (Defl6x_1.gzx_regions with deflate()'s own 64-byte frame added) *)
Definition gzx_regions6u (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (sp : Z) : franges :=
  [(sp - DEFL_K6u, DEFL_K6u); (S, ds6u_SIZE); (p_window p, 2 * ds_w_size ds); (p_prev p, 2 * ds_w_size ds);
   (p_head p, 2 * ds_hash_size ds); (p_pending_buf p, ds_lit_bufsize ds * 4); (p_strm p, zsl_SIZE);
   (zp_out zp, Z.of_nat (length (cs_out_rev (ds_strm ds))) + cs_avail_out (ds_strm ds))].

Definition gzx_apart6u (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (sp G E N C : Z) (h : gz_header) : Prop :=
  (forall o w, In (o, w) Defl6x_1.gzx_rcells -> disj_franges (gzx_regions6u S p zp ds sp) (G + o) w)   (* r2: the 8 read cells, was the whole 80 bytes *)
  /\ (E <> 0 -> disj_franges (gzx_regions6u S p zp ds sp) E (Z.land (gzh_extra_len h) 65535))
  /\ (forall l, gzh_name h = Some l -> disj_franges (gzx_regions6u S p zp ds sp) N (Z.of_nat (Defl6x_1.nul_len l) + 1))
  /\ (forall l, gzh_comment h = Some l -> disj_franges (gzx_regions6u S p zp ds sp) C (Z.of_nat (Defl6x_1.nul_len l) + 1)).

(* deflate_run6u (Defl6uApi) with the header record: the model is deflate_core_g gzh; when gzhead <> 0 the record's
   cells are at the call and apart from what deflate() writes. Keep the other premises and the post in step with
   Defl6uApi.deflate_run6u. *)
Definition deflate_run6ug (ROM : (word -> option byte) -> Prop) (SAFEG : gz_header -> deflate_state -> Z -> Prop) : Prop :=
  forall (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state)
         (flush : Z) (ra : word) (sp : Z) (regs : bvmap 5 word) (gzh : gz_header) (E N C : Z),
    ZRH6u DEFL_K6u mem S sp p zp ds -> rom_clear mem AddrU.img_lo AddrU.a___init_ssp_1 -> DPTRS6u S p zp ->
    0 < zp_in zp \/ cs_avail_in (ds_strm ds) = 0 ->
    ret_ok ra -> ZR6u mem S p zp ds -> ROM mem ->
    (ds_gzhead ds <> 0 -> Defl6x_1.gzx_cells mem (ds_gzhead ds) E N C gzh /\ gzx_apart6u S p zp ds sp (ds_gzhead ds) E N C gzh) ->
    SAFEG gzh ds flush ->
    getr regs 10 = zw (p_strm p) -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
    exists R m',
      msteps s6u_segs (mkst regs (zw A6U_DEFLATE) mem s6u_rom) (mkst R ra m' s6u_rom)
      /\ ZR6u m' S p zp (fst (deflate_core_g gzh ds flush))
      /\ getr R 10 = zw (snd (deflate_core_g gzh ds flush))
      /\ getr R 2 = zw sp
      /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r)
      /\ agree_out (ZRFo DEFL_K6u S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm (fst (deflate_core_g gzh ds flush))))))) mem m'
      /\ rod6u m'
      /\ ROM m'
      /\ (forall x, mem x <> None -> m' x <> None)
      /\ lzk ds (fst (deflate_core_g gzh ds flush))
      /\ getr R 1 = ra.
End FXG.
