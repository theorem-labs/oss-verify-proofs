(* Machine-generated data computed from the task's compiled program image. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
Import (notations) ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateState InflateCarDef InflateCarReq.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPathS.    
Import ListNotations.
Open Scope Z_scope.
Local Open Scope sm_scope.

#[local] Abbreviation SM := ZIface.SM.
#[local] Abbreviation sret := ZIface.sret.
#[local] Abbreviation gzhooks := ZHooksS.gzhooks.



Abbreviation Z_ERRNO := ZIface.Z_ERRNO (only parsing).
Abbreviation Z_STREAM_ERROR := ZIface.Z_STREAM_ERROR (only parsing).
Abbreviation Z_DATA_ERROR := ZIface.Z_DATA_ERROR (only parsing).
Abbreviation Z_BUF_ERROR := ZIface.Z_BUF_ERROR (only parsing).
Abbreviation EAGAIN := SysState.EAGAIN (only parsing).
Definition GZ_LOAD_MAX : Z := 1073741824.    

 
Fixpoint upd_at (l : list Z) (i : nat) (v : Z) : list Z :=
  match l, i with
  | [], _ => []
  | _ :: t, O => v :: t
  | h :: t, S k => h :: upd_at t k v
  end.
 
Fixpoint write_at (l : list Z) (i : nat) (bs : list Z) : list Z :=
  match bs with
  | [] => l
  | b :: r => write_at (upd_at l i b) (S i) r
  end.


Fixpoint fwd_copy (l : list Z) (src dst : nat) (n : nat) : list Z :=
  match n with
  | O => l
  | S k => fwd_copy (upd_at l dst (nth src l 0)) (S src) (S dst) k
  end.



Definition gz_rhinv (g : gzst) : Prop :=
  gz_mode g = GZ_READ
  /\ (gz_how g = LOOK \/ gz_how g = COPY \/ gz_how g = GZIP)
  /\ ((gz_size g = 0 /\ gz_in g = None /\ gz_out g = None)
      \/ (0 < gz_size g /\ exists bi ii bo oo, gz_in g = Some (bi, ii) /\ Z.of_nat (length ii) = gz_size g
                                            /\ gz_out g = Some (bo, oo) /\ Z.of_nat (length oo) = 2 * gz_size g))
  /\ 0 <= gz_have g /\ (0 < gz_have g -> 0 <= gz_next g /\ gz_next g + gz_have g <= 2 * gz_size g)
  /\ 0 <= gz_avail_in g <= gz_size g
  /\ (0 < gz_avail_in g -> exists q, gz_next_in g = GpBuf q /\ 0 <= q /\ q + gz_avail_in g <= gz_size g)
  /\ 0 <= gz_skip g
  /\ (gz_again g = 0 \/ gz_again g = 1) /\ (gz_eof g = 0 \/ gz_eof g = 1) /\ (gz_past g = 0 \/ gz_past g = 1)
  /\ (gz_how g = GZIP -> exists z st, gz_strm g = GzInf z st)
  /\ (0 < gz_size g -> exists z st, gz_strm g = GzInf z st)
  

  /\ 8 <= gz_want g <= 65536 /\ gz_size g <= 65536
  

  /\ (gz_size g = 0 -> gz_strm g = GzNoStrm)
  

  /\ (forall z st, gz_strm g = GzInf z st ->
        InflateCarDef.CAR st /\ InflateCarReq.CARq st /\ InflateCarReq.CARw st /\ InflateState.is_head st = 0)
  /\ In (gz_err g) [Z_OK; Z_BUF_ERROR; Z_ERRNO; Z_STREAM_ERROR; Z_DATA_ERROR; Z_MEM_ERROR]
  

  /\ GzPathS.gz_path_ok g.
Definition gz_rinv (g : gzst) : Prop := gz_rhinv g /\ gz_have g = 0.

 
Lemma gz_rhinv_bufs : forall g, gz_rhinv g -> gz_size g <> 0 ->
  (exists bi ii, gz_in g = Some (bi, ii)) /\ (exists bo oo, gz_out g = Some (bo, oo)) /\ (exists z st, gz_strm g = GzInf z st).
Proof.
  intros g (_ & _ & B & _ & _ & _ & _ & _ & _ & _ & _ & _ & S & _) Hs.
  destruct B as [(Z0 & _ & _)|(Hp & bi & ii & bo & oo & Hi & _ & Ho & _)]; [contradiction|].
  split; [exists bi, ii; exact Hi|]. split; [exists bo, oo; exact Ho|]. exact (S Hp).
Qed.
Lemma gz_rhinv_nostrm : forall g, gz_rhinv g -> gz_size g = 0 -> gz_strm g = GzNoStrm.
Proof. intros g (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & N0 & _) Hs. exact (N0 Hs). Qed.
 
Lemma gz_rhinv_want : forall g, gz_rhinv g -> 8 <= gz_want g <= 65536 /\ gz_size g <= 65536.
Proof. intros g (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & W & S & _). exact (conj W S). Qed.
 
Lemma gz_rhinv_path : forall g, gz_rhinv g -> GzPathS.gz_path_ok g.
Proof. intros g (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & P). exact P. Qed.
 
Lemma gz_rhinv_path_req : forall g, gz_rhinv g -> Z.of_nat (length (gz_path g)) + 43 <= 8388640.
Proof.
  intros g H. pose proof (gz_rhinv_path g H) as P. unfold GzPathS.gz_path_ok, GzPathS.GZ_PATH_MAX in P. lia.
Qed.

Section ReadModels.
   
  Variable strerror_m : Z -> list Z.
  

  Variable gz_error_h : forall {G : Type}, gzhooks G -> gzst -> Z -> option (list Z) -> SM G gzst.
  Context {G : Type} (hk : gzhooks G).

   
  

  Fixpoint gz_load_loop (fuel : nat) (fd len : Z) (acc : list Z) : SM G (Z * list Z) :=
    match fuel with
    | O => sret (0, acc)
    | S f =>
        let have := Z.of_nat (length acc) in
        let get := Z.min (len - have) GZ_LOAD_MAX in
        do r <- ZHooksS.gh_read hk fd get ;
        let '(ret, bytes) := r in
        if ret <=? 0 then sret (ret, acc)
        else if have + ret <? len then gz_load_loop f fd len (acc ++ bytes)
        else sret (ret, acc ++ bytes)
    end.

  

  Definition gz_load_m (g : gzst) (len : Z) : SM G (Z * list Z * gzst) :=
    let g0 := gz_set_again 0 g in
    do _ <- ZHooksS.gh_set_errno hk 0 ;
    do r <- gz_load_loop (S (Z.to_nat len)) (gz_fd g) len [] ;
    let '(ret, bytes) := r in
    if ret <? 0 then
      do e <- ZHooksS.gh_errno hk ;
      if e =? EAGAIN then
        let g1 := gz_set_again 1 g0 in
        if negb (length bytes =? 0)%nat then sret (0, bytes, g1)
        else do g2 <- gz_error_h hk g1 Z_ERRNO (Some (strerror_m e)) ; sret (-1, bytes, g2)
      else do g2 <- gz_error_h hk g0 Z_ERRNO (Some (strerror_m e)) ; sret (-1, bytes, g2)
    else if ret =? 0 then sret (0, bytes, gz_set_eof 1 g0)
    else sret (0, bytes, g0).

  

  Definition gz_avail_m (g : gzst) : SM G (Z * gzst) :=
    if negb ((gz_err g =? Z_OK) || (gz_err g =? Z_BUF_ERROR)) then sret (-1, g)
    else if negb (gz_eof g =? 0) then sret (0, g)
    else match gz_in g with
         | None => sret (0, g)
         | Some (bi, ii) =>
             let ai := gz_avail_in g in
             let ii1 := if ai =? 0 then ii
                        else match gz_next_in g with
                             | GpBuf q => if q =? 0 then ii else fwd_copy ii (Z.to_nat q) 0 (Z.to_nat ai)
                             | GpAt _ => ii
                             end in
             do r <- gz_load_m (gz_set_in (Some (bi, ii1)) g) (gz_size g - ai) ;
             let '(rc, bytes, g1) := r in
             let g2 := gz_set_in (Some (bi, write_at ii1 (Z.to_nat ai) bytes)) g1 in
             if rc =? -1 then sret (-1, g2)
             else sret (0, gz_set_next_in (GpBuf 0) (gz_set_avail_in (ai + Z.of_nat (length bytes)) g2))
         end.
End ReadModels.



Section ReadModels2.
  Variable strerror_m : Z -> list Z.
  Variable gz_error_h : forall {G : Type}, gzhooks G -> gzst -> Z -> option (list Z) -> SM G gzst.
   
  Variable gz_look_m : forall {G : Type}, gzhooks G -> gzst -> SM G (Z * gzst).
  

  Inductive gz_target := GzToOut | GzToUser.
  Variable gz_decomp_m : forall {G : Type}, gzhooks G -> gzst -> gz_target -> Z -> SM G (Z * list Z * gzst).
  Context {G : Type} (hk : gzhooks G).

  Let load := gz_load_m strerror_m (@gz_error_h) hk.

   
  Definition gz_set_xfer (have next pos skip : Z) (g : gzst) : gzst := gz_set_skip skip (gz_set_x have next pos g).

   
  Definition msg_state_corrupt : list Z := [115; 116; 97; 116; 101; 32; 99; 111; 114; 114; 117; 112; 116].
  Definition msg_unexpected_eof : list Z :=
    [117; 110; 101; 120; 112; 101; 99; 116; 101; 100; 32; 101; 110; 100; 32; 111; 102; 32; 102; 105; 108; 101].
  Definition msg_too_long : list Z :=    
    [114; 101; 113; 117; 101; 115; 116; 32; 100; 111; 101; 115; 32; 110; 111; 116; 32; 102; 105; 116; 32; 105; 110;
     32; 97; 110; 32; 105; 110; 116].

  

  Definition gz_skip_have_m (g : gzst) : gzst :=
    let n := Z.min (gz_have g) (gz_skip g) in
    

    gz_set_xfer (gz_have g - n) (gz_next g + n) (SysState.s64 (gz_pos g + n)) (gz_skip g - n) g.

   
  Definition gz_serious (g : gzst) : bool := negb ((gz_err g =? Z_OK) || (gz_err g =? Z_BUF_ERROR)).
  Fixpoint gz_fetch_loop (fuel : nat) (g : gzst) : SM G (Z * gzst) :=
    match fuel with
    | O => sret (-1, g)
    | S f =>
        let again (g1 : gzst) :=
          if (gz_have g1 =? 0) && ((gz_eof g1 =? 0) || (0 <? gz_avail_in g1)) then gz_fetch_loop f g1
          else sret (0, g1) in
        if gz_how g =? LOOK then
          do r <- gz_look_m hk g ;
          let '(rc, g1) := r in
          if rc =? -1 then sret (-1, g1)
          else if gz_how g1 =? LOOK then sret (0, g1)
          else again g1
        else if gz_how g =? COPY then
           
          match gz_out g with
          | None => sret (-1, g)
          | Some (bo, oo) =>
              let g0 := gz_set_xfer (gz_have g) 0 (gz_pos g) (gz_skip g) g in
              do r <- load g0 (2 * gz_size g) ;
              let '(rc, bytes, g1) := r in
              let g2 := gz_set_have (Z.of_nat (length bytes)) (gz_set_out (Some (bo, write_at oo 0 bytes)) g1) in
              if rc =? -1 then sret (-1, g2) else sret (0, g2)
          end
        else if gz_how g =? GZIP then
          do r <- gz_decomp_m hk g GzToOut (2 * gz_size g) ;
          let '(rc, _, g1) := r in
          if rc =? -1 then sret (-1, g1) else again g1
        else do g1 <- gz_error_h hk g Z_STREAM_ERROR (Some msg_state_corrupt) ; sret (-1, g1)
    end.
  Definition gz_fetch_m (fuel : nat) (g : gzst) : SM G (Z * gzst) :=
    if gz_serious g && (gz_again g =? 0) then sret (-1, g) else gz_fetch_loop fuel g.

  

  Fixpoint gz_skip_loop (fuel : nat) (ffuel : nat) (g : gzst) : SM G (Z * gzst) :=
    match fuel with
    | O => sret (-1, g)
    | S f =>
        let next g1 := if gz_skip g1 =? 0 then sret (0, g1) else gz_skip_loop f ffuel g1 in
        if negb (gz_have g =? 0) then next (gz_skip_have_m g)
        else if (negb (gz_eof g =? 0)) && (gz_avail_in g =? 0) then
          do g1 <- (if (gz_how g =? GZIP) && (gz_err g =? Z_OK)
                    then gz_error_h hk g Z_BUF_ERROR (Some msg_unexpected_eof) else sret g) ;
          sret (0, gz_set_past 1 (gz_set_xfer (gz_have g1) (gz_next g1) (gz_pos g1) 0 g1))
        else
          do r <- gz_fetch_m ffuel g ;
          let '(rc, g1) := r in
          if (rc =? -1) && (gz_have g1 =? 0) then sret (-1, g1) else next g1
    end.
  Definition gz_skip_m (fuel ffuel : nat) (g : gzst) : SM G (Z * gzst) := gz_skip_loop fuel ffuel g.

  

  Fixpoint gz_read_loop (fuel : nat) (ffuel : nat) (len : Z) (acc : list Z) (g : gzst) : SM G (list Z * gzst) :=
    match fuel with
    | O => sret (acc, g)
    | S f =>
        let n0 := Z.min len 4294967295 in
        let progress n bytes (err : bool) g1 :=
           
          let g2 := gz_set_xfer (gz_have g1) (gz_next g1) (SysState.s64 (gz_pos g1 + n)) (gz_skip g1) g1 in
          if (len - n =? 0) || err then sret (acc ++ bytes, g2)
          else gz_read_loop f ffuel (len - n) (acc ++ bytes) g2 in
        if negb (gz_have g =? 0) then
          let n := Z.min n0 (gz_have g) in
          let bytes := match gz_out g with
                       | Some (_, oo) => firstn (Z.to_nat n) (skipn (Z.to_nat (gz_next g)) oo)
                       | None => []
                       end in
          let g1 := gz_set_xfer (gz_have g - n) (gz_next g + n) (gz_pos g) (gz_skip g) g in
          progress n bytes (negb (gz_err g =? Z_OK)) g1
        else if (negb (gz_eof g =? 0)) && (gz_avail_in g =? 0) then
          do g1 <- (if (gz_how g =? GZIP) && (gz_err g =? Z_OK)
                    then gz_error_h hk g Z_BUF_ERROR (Some msg_unexpected_eof) else sret g) ;
          sret (acc, g1)
        else if (gz_how g =? LOOK) || (n0 <? 2 * gz_size g) then
          do r <- gz_fetch_m ffuel g ;
          let '(rc, g1) := r in
          let err := (rc =? -1) && (gz_have g1 =? 0) in
          if (len =? 0) || err then sret (acc, g1)
          else gz_read_loop f ffuel len acc g1
        else if gz_how g =? COPY then
          do r <- load g n0 ;
          let '(rc, bytes, g1) := r in
          progress (Z.of_nat (length bytes)) bytes (rc =? -1) g1
        else
          do r <- gz_decomp_m hk g GzToUser n0 ;
          let '(rc, bytes, g1) := r in
          let n := gz_have g1 in
          progress n bytes (rc =? -1) (gz_set_have 0 g1)
    end.
  Definition gz_read_m (fuel sfuel ffuel : nat) (len : Z) (g : gzst) : SM G (list Z * gzst) :=
    if len =? 0 then sret ([], g)
    else
      do r0 <- (if gz_skip g =? 0 then sret (0, g) else gz_skip_m sfuel ffuel g) ;
      let '(rc0, g0) := r0 in
      if rc0 =? -1 then sret ([], g0)
      else
        do r <- gz_read_loop fuel ffuel len [] g0 ;
        let '(bytes, g1) := r in
        let got := Z.of_nat (length bytes) in
        let g2 := if (negb (len - got =? 0)) && (negb (gz_eof g1 =? 0)) then gz_set_past 1 g1 else g1 in
        sret (bytes, g2).

   
  Definition gzread_m (fuel sfuel ffuel : nat) (len : Z) (g : gzst) : SM G (Z * list Z * gzst) :=
    if negb (gz_mode g =? GZ_READ) then sret (-1, [], g)
    else if gz_serious g && (gz_again g =? 0) && (gz_have g =? 0) then sret (-1, [], g)
    else
      do g0 <- (if negb (gz_again g =? 0) then gz_error_h hk g Z_OK None else sret g) ;
      if 2147483648 <=? len then
        do g1 <- (if negb (gz_serious g0) then gz_error_h hk g0 Z_STREAM_ERROR (Some msg_too_long) else sret g0) ;
        sret (-1, [], g1)
      else
        do r <- gz_read_m fuel sfuel ffuel len g0 ;
        let '(bytes, g1) := r in
        if (length bytes =? 0)%nat then
          if gz_serious g1 then sret (-1, bytes, g1)
          else if negb (gz_again g1 =? 0) then
            do e <- ZHooksS.gh_errno hk ;
            do g2 <- gz_error_h hk g1 Z_ERRNO (Some (strerror_m e)) ; sret (-1, bytes, g2)
          else sret (0, bytes, g1)
        else sret (Z.of_nat (length bytes), bytes, g1).
End ReadModels2.



From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateState Inflate InflateSync InflateHead GzHeader ZApiMisc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqS.

 
Abbreviation msg_oom := GzqS.gz_oom_bytes (only parsing).

Section ReadModels3.
  Variable strerror_m : Z -> list Z.
  Variable gz_error_h : forall {G : Type}, gzhooks G -> gzst -> Z -> option (list Z) -> SM G gzst.
  Context {G : Type} (hk : gzhooks G).

   
  Definition msg_inflate_corrupt : list Z :=    
    [105; 110; 116; 101; 114; 110; 97; 108; 32; 101; 114; 114; 111; 114; 58; 32; 105; 110; 102; 108; 97; 116; 101; 32;
     115; 116; 114; 101; 97; 109; 32; 99; 111; 114; 114; 117; 112; 116].
  Definition msg_data_error : list Z :=    
    [99; 111; 109; 112; 114; 101; 115; 115; 101; 100; 32; 100; 97; 116; 97; 32; 101; 114; 114; 111; 114].

   
  Definition init_bytes (f : Z -> Z) (n : Z) : list Z := map (fun k => f (Z.of_nat k)) (seq 0 (Z.to_nat n)).
   
  Definition gz_in_bytes (g : gzst) : list Z :=
    match gz_in g, gz_next_in g with
    | Some (_, ii), GpBuf q => firstn (Z.to_nat (gz_avail_in g)) (skipn (Z.to_nat q) ii)
    | _, _ => []
    end.
  Definition gz_free_opt (b : option N) : SM G unit :=
    match b with Some b => ZHooksS.gh_free hk b | None => sret tt end.
  

  Definition gz_inf_reset (g : gzst) : SM G gzst :=
    match gz_strm g with
    | GzInf z st =>
        do r <- InflateSync.inflateResetH_m (ZHooksS.gh_z hk) st z ;
        let '(st', z', _) := r in sret (gz_set_strm (GzInf z' st') g)
    | _ => sret g
    end.
   
  Definition gz_magic4 (bs : list Z) : bool :=
    match bs with
    | b0 :: b1 :: b2 :: b3 :: _ => (b0 =? 31) && (b1 =? 139) && (b2 =? 8) && (b3 <? 32)
    | _ => false
    end.

  

  Definition gz_look_alloc (g : gzst) : SM G (bool * gzst) :=
    if negb (gz_size g =? 0) then sret (true, g)
    else
      let w := gz_want g in
      let w2 := (2 * w) mod 4294967296 in
      do ri <- ZHooksS.gh_malloc hk w ;
      do ro <- ZHooksS.gh_malloc hk w2 ;
      match ri, ro with
      | Some (bi, fi), Some (bo, fo) =>
          let g1 := gz_set_avail_in 0 (gz_set_next_in (GpAt 0)
                      (gz_set_size w (gz_set_out (Some (bo, init_bytes fo w2)) (gz_set_in (Some (bi, init_bytes fi w)) g)))) in
           
          do r <- Inflate.inflateInit2_m InflateState.ivar_16 (ZHooksS.gh_z hk) (ZIface.mkZCall [] 0 ZIface.zstrm0) 31 ;
          let '(ost, zr) := r in
          match ost with
          | Some st => sret (true, gz_set_strm (GzInf (ZIface.zr_strm zr) st) g1)
          | None =>
              do _ <- ZHooksS.gh_free hk bo ;
              do _ <- ZHooksS.gh_free hk bi ;
              do g2 <- gz_error_h hk (gz_set_size 0 (gz_set_out None (gz_set_in None g1))) Z_MEM_ERROR (Some msg_oom) ;
              sret (false, g2)
          end
      | _, _ =>
          do _ <- gz_free_opt (option_map fst ro) ;
          do _ <- gz_free_opt (option_map fst ri) ;
          do g2 <- gz_error_h hk (gz_set_out None (gz_set_in None g)) Z_MEM_ERROR (Some msg_oom) ;
          sret (false, g2)
      end.

   
  Definition gz_look_m (g : gzst) : SM G (Z * gzst) :=
    do r0 <- gz_look_alloc g ;
    let '(ok, g1) := r0 in
    if negb ok then sret (-1, g1)
    else if (gz_direct g1 =? -1) || (gz_junk g1 =? 0) then
       
      let commit (g2 : gzst) :=
        do g3 <- gz_inf_reset g2 ;
        sret (0, gz_set_direct 0 (gz_set_junk (if gz_junk g2 =? -1 then 0 else 1) (gz_set_how GZIP g3))) in
      if (gz_junk g1 =? 0) && (gz_avail_in g1 =? 0) then
        do ra <- gz_avail_m strerror_m (@gz_error_h) hk g1 ;
        let '(rc, g2) := ra in
        if rc =? -1 then sret (-1, g2)
        else if gz_avail_in g2 =? 0 then sret (0, g2)
        else commit g2
      else commit g1
    else
      do ra <- gz_avail_m strerror_m (@gz_error_h) hk g1 ;
      let '(rc, g2) := ra in
      if rc =? -1 then sret (-1, g2)
      else if (gz_avail_in g2 =? 0) || ((negb (gz_again g2 =? 0)) && (gz_avail_in g2 <? 4)) then sret (0, g2)
      else if (3 <? gz_avail_in g2) && gz_magic4 (gz_in_bytes g2) then
        do g3 <- gz_inf_reset g2 ;
        sret (0, gz_set_direct 0 (gz_set_junk 0 (gz_set_how GZIP g3)))
      else
         
        let bs := gz_in_bytes g2 in
        let g3 := match gz_out g2 with Some (bo, oo) => gz_set_out (Some (bo, write_at oo 0 bs)) g2 | None => g2 end in
        sret (0, gz_set_how COPY (gz_set_avail_in 0 (gz_set_x (gz_avail_in g2) 0 (gz_pos g2) g3))).

  

  Fixpoint gz_decomp_loop (fuel : nat) (had ret : Z) (acc : list Z) (g : gzst) : SM G (Z * list Z * gzst) :=
    match fuel with
    | O => sret (ret, acc, g)
    | S f =>
        let left := had - Z.of_nat (length acc) in
        do ra <- (if gz_avail_in g =? 0 then gz_avail_m strerror_m (@gz_error_h) hk g else sret (0, g)) ;
        let '(rc, g1) := ra in
        if rc =? -1 then sret (gz_err g1, acc, g1)
        else if gz_avail_in g1 =? 0 then
          do g2 <- (if gz_again g1 =? 0 then gz_error_h hk g1 Z_BUF_ERROR (Some msg_unexpected_eof) else sret g1) ;
          sret (ret, acc, g2)
        else
          match gz_strm g1 with
          | GzInf z st =>
               
              do ri <- InflateHead.inflate_hm InflateState.ivar_16 (ZHooksS.gh_z hk) st
                         (ZIface.mkZCall (gz_in_bytes g1) left z) ZIface.Z_NO_FLUSH GzHeader.gz_header_zero ;
              let '((st', zr), _) := ri in
              let k := ZIface.zr_consumed zr in
              let acc' := acc ++ ZIface.zr_output zr in
              let q := match gz_next_in g1 with GpBuf q => q | GpAt _ => 0 end in
              let g2 := gz_set_strm (GzInf (ZIface.zr_strm zr) st')
                          (gz_set_avail_in (gz_avail_in g1 - k) (gz_set_next_in (GpBuf (q + k)) g1)) in
              let g2 := if (0 <? Z.of_nat (length acc')) then gz_set_junk 0 g2 else g2 in
              let r := ZIface.zr_rc zr in
              if (r =? ZIface.Z_STREAM_ERROR) || (r =? ZIface.Z_NEED_DICT) then
                do g3 <- gz_error_h hk g2 Z_STREAM_ERROR (Some msg_inflate_corrupt) ; sret (r, acc', g3)
              else if r =? ZIface.Z_MEM_ERROR then
                do g3 <- gz_error_h hk g2 Z_MEM_ERROR (Some msg_oom) ; sret (r, acc', g3)
              else if r =? ZIface.Z_DATA_ERROR then
                if gz_junk g2 =? 1 then sret (Z_OK, acc', gz_set_how LOOK (gz_set_eof 1 (gz_set_avail_in 0 g2)))
                else
                  let zm := ZIface.zs_msg (ZIface.zr_strm zr) in
                  do g3 <- gz_error_h hk g2 Z_DATA_ERROR
                             (Some (if zm =? ZIface.MSG_NULL then msg_data_error else ZApiMisc.zmsg zm)) ;
                  sret (r, acc', g3)
              else if (had - Z.of_nat (length acc') =? 0) || (r =? ZIface.Z_STREAM_END) then sret (r, acc', g2)
              else gz_decomp_loop f had r acc' g2
          | _ => sret (Z_STREAM_ERROR, acc, g1)    
          end
    end.

  

  Definition gz_decomp_m (fuel : nat) (g : gzst) (tgt : gz_target) (n : Z) : SM G (Z * list Z * gzst) :=
    do r <- gz_decomp_loop fuel n Z_OK [] g ;
    let '(ret, bytes, g1) := r in
    let have := Z.of_nat (length bytes) in
    let g2 := match tgt with
              | GzToOut =>
                  match gz_out g1 with
                  | Some (bo, oo) => gz_set_x have 0 (gz_pos g1) (gz_set_out (Some (bo, write_at oo 0 bytes)) g1)
                  | None => gz_set_have have g1
                  end
              | GzToUser => gz_set_have have g1
              end in
    if ret =? ZIface.Z_STREAM_END then sret (0, bytes, gz_set_how LOOK (gz_set_junk 0 g2))
    else sret (if ret =? Z_OK then 0 else -1, bytes, g2).
End ReadModels3.



Definition GZ_RD_FILE_MAX : Z := 1048576.
Definition GZ_RD_BUF_MAX : Z := 65536.
Definition GZ_RD_LEN_MAX : Z := 32768.
Definition GZ_RD_FUEL : nat := Z.to_nat (4 * (GZ_RD_FILE_MAX + 3 * GZ_RD_BUF_MAX + GZ_RD_LEN_MAX) + 64).
