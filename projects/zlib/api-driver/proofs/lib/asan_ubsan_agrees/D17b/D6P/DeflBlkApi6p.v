(*                    (P deflate kit (0)): the P twin of                 on the dsl plain image.                   (tablify value mode
   against src/d6p/AddrEP.v = AddrP names with efl values) +                (6 -> 6p names, s6_segs -> DPImg.psegs,
   DS6 -> DP/Zd/DS6p). D6S's code IS the dsl-P code modulo relocation, so the statements and proofs are D6S's. NEW. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrEP.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel DSLayout ZSLayout FillWinMem RomRead TreesRod.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel DeflateLz DeflateBlk FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Callee6p TreesRod6p.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition zsl_outA (mem : word -> option byte) (zp : zs_ptrs) (st : cstrm) : Prop :=
  cells DPImg.psegs mem (zp_out zp) 1 1 (Z.of_nat (length (cs_out_rev st)))
        (fun i => nth (Z.to_nat i) (cs_output st) 0).

(* [comment removed for export] *)
Definition ZR6p (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) : Prop :=
  ds6p_scalars mem S p ds /\ ds6p_arrays mem S ds /\ tree_lens ds
  /\ ds6p_windowA mem p ds /\ ds6p_prevA mem p ds /\ ds6p_headA mem p ds /\ ds6p_pendA mem p ds
  /\ zsl_scalars DPImg.psegs mem (p_strm p) zp S (ds_strm ds)
  /\ zsl_input DPImg.psegs mem zp (ds_strm ds)
  /\ zsl_outA mem zp (ds_strm ds).

(* [comment removed for export] *)
Definition zr_regions (K S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) : list (Z * Z) :=
  [(sp - K, K); (S, ds6p_SIZE); (p_window p, 2 * ds_w_size ds); (p_prev p, 2 * ds_w_size ds);
   (p_head p, 2 * ds_hash_size ds); (p_pending_buf p, ds_lit_bufsize ds * 4); (p_strm p, zsl_SIZE);
   (zp_out zp, Z.of_nat (length (cs_out_rev (ds_strm ds))) + cs_avail_out (ds_strm ds));
   (zp_in zp, arr_len (cs_input (ds_strm ds)))].

(* [comment removed for export] *)
Definition ZRF (K S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) : franges :=
  [(sp - K, K); (S, ds6p_SIZE); (p_window p, 2 * ds_w_size ds); (p_prev p, 2 * ds_w_size ds);
   (p_head p, 2 * ds_hash_size ds); (p_pending_buf p, ds_lit_bufsize ds * 4); (p_strm p, zsl_SIZE);
   (zp_out zp, Z.of_nat (length (cs_out_rev (ds_strm ds))) + cs_avail_out (ds_strm ds))].

(* [comment removed for export] *)
Definition ZRFo (K S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (olen' : Z) : franges :=
  [(sp - K, K); (S, ds6p_SIZE); (p_window p, 2 * ds_w_size ds); (p_prev p, 2 * ds_w_size ds);
   (p_head p, 2 * ds_hash_size ds); (p_pending_buf p, ds_lit_bufsize ds * 4); (p_strm p, zsl_SIZE);
   (zp_out zp, olen')].

(* [comment removed for export] *)
(* 1.4 pilot: 1.4 has no .got slot for _length_code / _dist_code (both LOCAL now); the range is kept on _length_code so the shape of rod6p carries, and got6p_ok is gone: a walk that loaded the slot is a re-walk *)
Definition got6p_clear (mem : word -> option byte) : Prop := rom_clear mem AddrP.d__length_code (addr! (AddrP.d__length_code + 0x10)).

(*                   (1.4): flush's 1.4 DeflSlow6_5 / 5b still carry the two 8-byte cells of this read-only range (they
   no longer read them: the tables are reached pc-relatively). On the driver the range is the first 16 bytes of
   _length_code (0, 1, .., 7, 8, 8, 9, 9, 10, 10, 11, 11: read from the stripped 1.4 ELF at _length_code+0x0), so got6p_ok
   states those bytes. *)
Lemma got6p_ok : chk_rom DPImg.psegs AddrP.d__length_code (tab64_byte (fun i => if i =? 0 then 0x0706050403020100 else 0x0b0b0a0a09090808)) 16 = true.
Proof. vm_compute. reflexivity. Qed.


(* [comment removed for export] *)
Definition rod6p (mem : word -> option byte) : Prop := trees_rod_clear6p mem /\ got6p_clear mem.

(* [comment removed for export] *)
Record ZRH6p (K : Z) (mem : word -> option byte) (S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) : Prop := {
  zrh_sp : K <= sp <= 2 ^ 63;
  zrh_rng : Forall (fun r => 0 <= fst r /\ fst r + snd r <= 2 ^ 63) (zr_regions K S sp p zp ds);
  zrh_in : zp_in zp + arr_len (cs_input (ds_strm ds)) < 2 ^ 63;
  zrh_W : 0 < p_window p;
  zrh_HD : 2 <= p_head p;
  zrh_PV : 2 <= p_prev p;
  zrh_map : Forall (fun r => mapped mem (fst r) (snd r)) (ZRF K S sp p zp ds);
  zrh_apart : apart_all (zr_regions K S sp p zp ds);
  zrh_rod : rod6p mem;
  zrh_img : forall x, in_franges (ZRF K S sp p zp ds) x -> IMG6P_LO <= x < IMG6P_HI -> False;
  (* [comment removed for export] *)
  zrh_O : 0 < zp_out zp }.

(* [comment removed for export] *)
Definition bs_code (b : block_state) : Z :=
  match b with need_more => 0 | block_done => 1 | finish_started => 2 | finish_done => 3 end.

(* [comment removed for export] *)
Definition LZ_CLOB : list reg := [1; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.

(* [comment removed for export] *)
(* [comment removed for export] *)Definition DSLOW_FRAME6 : Z := 336.

(* [comment removed for export] *)
Definition lzk (ds X : deflate_state) : Prop :=
  ds_w_size X = ds_w_size ds /\ ds_hash_size X = ds_hash_size ds /\ ds_lit_bufsize X = ds_lit_bufsize ds
  /\ arr_len (ds_window X) = 2 * ds_w_size ds /\ arr_len (ds_prev X) = ds_w_size ds /\ arr_len (ds_head X) = ds_hash_size ds
  /\ arr_len (ds_pending_buf X) = ds_lit_bufsize ds * 4
  /\ cs_input (ds_strm X) = cs_input (ds_strm ds)
  /\ Z.of_nat (length (cs_out_rev (ds_strm X))) + cs_avail_out (ds_strm X)
     = Z.of_nat (length (cs_out_rev (ds_strm ds))) + cs_avail_out (ds_strm ds)
  /\ 0 <= cs_avail_out (ds_strm X)
  /\ Z.of_nat (length (cs_out_rev (ds_strm ds))) <= Z.of_nat (length (cs_out_rev (ds_strm X))).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition lz_contract6p (ROM : (word -> option byte) -> Prop) (entry K : Z)
           (f : deflate_state -> Z -> deflate_state * block_state)
           (SAFE : deflate_state -> Z -> Prop) : Prop :=
  forall (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state)
         (flush : Z) (ra : word) (sp : Z) (regs : bvmap 5 word),
    ZRH6p K mem S sp p zp ds -> ret_ok ra -> ZR6p mem S p zp ds -> ROM mem -> SAFE ds flush ->
    0 <= flush <= 5 ->
    getr regs 10 = zw S -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
    exists R m',
      msteps DPImg.psegs (mkst regs (zw entry) mem s6p_rom) (mkst R ra m' s6p_rom)
      /\ ZR6p m' S p zp (fst (f ds flush))
      /\ getr R 10 = zw (bs_code (snd (f ds flush)))
      /\ getr R 2 = zw sp
      /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r)
      /\ agree_out (ZRFo K S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm (fst (f ds flush))))))) mem m'
      /\ rod6p m'
      /\ ROM m'
      /\ (forall x, mem x <> None -> m' x <> None)
      /\ lzk ds (fst (f ds flush)).

Definition A6P_DEFLATE_SLOW : Z := AddrP.f_deflate_slow.

Definition deflate_slow_run6p (ROM : (word -> option byte) -> Prop) (SAFE : deflate_state -> Z -> Prop) : Prop :=
  lz_contract6p ROM A6P_DEFLATE_SLOW DSLOW_FRAME6 deflate_slow SAFE.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
End FXG.
